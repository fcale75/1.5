import ACSP.Levi
import ACSP.OddTowerGram

/-! # Restricting a twisted quotient to the three distinguished coordinates -/
namespace ACSP.Sp.PlaneTest
open Matrix Shear Frequency
open scoped Matrix

variable {P I J k V : Type*} [Field P] [Fintype I] [DecidableEq I]
    [Field k] [AddCommGroup V] [Module k V]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)

def frequency (ρ : GroupSp I P →* V ≃ₗ[k] V) (M : Matrix I I P) (x : V) : Prop :=
  Occurs (ρ.comp (N I P).subtype) (traceChar add M) x

omit [DecidableEq I] in
theorem trace_change_full (M U B : Matrix I I P) :
    trace (M * (U * B * Uᵀ)) = trace ((Uᵀ * M * U) * B) := by
  rw [trace_mul_cycle',← Matrix.mul_assoc,← Matrix.mul_assoc]

section
variable (ρ : GroupSp I P →* V ≃ₗ[k] V)

theorem transport {M : Matrix I I P} {x : V} (h : frequency add ρ M x) (A : GL I P) :
    frequency add ρ (A.valᵀ * M * A.val) (ρ (levi A)⁻¹ x) := by
  obtain ⟨f,nz,eq⟩ := (functional _ _ _).mp h
  apply (functional _ _ _).mpr
  refine ⟨f.comp (ρ (levi A)).toLinearMap,?_,?_⟩
  · change f (ρ (levi A) (ρ (levi A)⁻¹ x)) ≠ 0
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    exact nz
  intro b y
  obtain ⟨B,hB,rfl⟩ := param b
  change f (ρ (levi A) (ρ (upper B hB) y)) =
    (ψ (trace (A.valᵀ * M * A.val * B)) : k) * f (ρ (levi A) y)
  rw [← LinearEquiv.mul_apply,← map_mul,levi_shear,map_mul,
    LinearEquiv.mul_apply,← trace_change_full]
  exact eq (n _ (conjugate_param A B hB)) _

end

variable [Fintype J] [DecidableEq J]

def pad (J : Type*) (B : Matrix I I P) : Matrix (I ⊕ J) (I ⊕ J) P :=
  fromBlocks B 0 0 0

omit [Fintype I] [DecidableEq I] in
theorem pad_symm (J : Type*) {B : Matrix I I P} (hB : B.IsSymm) : (pad J B).IsSymm :=
  isSymm_fromBlocks_iff.mpr ⟨hB,transpose_zero,transpose_zero,isSymm_zero⟩

def OnShears (ι : GroupSp I P →* GroupSp (I ⊕ J) P) : Prop :=
  ∀ (B : Matrix I I P) (hB : B.IsSymm), ι (upper B hB) = upper (pad J B) (pad_symm J hB)

omit [DecidableEq I] [DecidableEq J] in
theorem trace_pad (M : Matrix (I ⊕ J) (I ⊕ J) P) (B : Matrix I I P) :
    trace (M * pad J B) = trace (M.toBlocks₁₁ * B) := by
  conv_lhs => arg 1; lhs; rw [← fromBlocks_toBlocks M]
  simp [pad,fromBlocks_multiply,Matrix.trace,Fintype.sum_sum_type]

variable (ρ : GroupSp (Fin 3 ⊕ J) P →* V ≃ₗ[k] V)
    {ι : GroupSp (Fin 3) P →* GroupSp (Fin 3 ⊕ J) P}

theorem restrict_frequency (act : OnShears ι)
    {M : Matrix (Fin 3 ⊕ J) (Fin 3 ⊕ J) P} {x : V} (h : frequency add ρ M x) :
    freq add (ρ.comp ι) M.toBlocks₁₁ x := by
  obtain ⟨f,nz,eq⟩ := (functional _ _ _).mp h
  apply (functional _ _ _).mpr
  refine ⟨f,nz,?_⟩
  intro b y
  obtain ⟨B,hB,rfl⟩ := param b
  change f (ρ (ι (upper B hB)) y) = (ψ (trace (M.toBlocks₁₁ * B)) : k) * f y
  rw [act B hB,← trace_pad]
  exact eq (n _ (pad_symm J hB)) y

theorem two_entries [NeZero (2:P)] (act : OnShears ι)
    {M : Matrix (Fin 3 ⊕ J) (Fin 3 ⊕ J) P} {x : V} (sym : M.IsSymm)
    (high : 1 < M.rank) (h : frequency add ρ M x) :
    ∃ (U : Mat P) (y : V), U.IsSymm ∧ U 0 0 * U 1 1 ≠ U 0 1 * U 1 0 ∧
      freq add (ρ.comp ι) U y := by
  obtain ⟨A,d,ha,hb,e⟩ := diagonalize (.inl 0) (.inl 1)
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (Sum.inl.inj h)) M sym high
  have occ := restrict_frequency add ρ act (transport add ρ h A)
  rw [e,toBlocks₁₁_diagonal] at occ
  refine ⟨_,_,isSymm_diagonal _,?_,occ⟩
  simpa [diagonal_apply] using mul_ne_zero ha hb

end ACSP.Sp.PlaneTest
