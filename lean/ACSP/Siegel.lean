import ACSP.ShearFixed
import ACSP.LowSubmodule

/-!
# The actual Siegel unipotent subgroup of the symplectic matrix group

The coordinates of a shear are recovered as the upper right block.
For three variables the trace pairing parametrizes every smooth
character. The subgroup is abelian and its t-power iterates tend to
one whenever t is topologically nilpotent.
-/
namespace ACSP.Sp
open Matrix Shear Frequency Filter Topology
open scoped Matrix

variable {P k I : Type*} [Field P] [Field k] [Fintype I] [DecidableEq I]

theorem upper_zero : upper (0 : Matrix I I P) isSymm_zero = 1 :=
  Subtype.ext fromBlocks_one

def N (I P : Type*) [Fintype I] [DecidableEq I] [Field P] : Subgroup (GroupSp I P) where
  carrier := uppers I P
  one_mem' := ⟨0,isSymm_zero,upper_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨B,hB,rfl⟩ ⟨C,hC,rfl⟩
    exact ⟨B+C,hB.add hC,(upper_add _ _ _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨B,hB,rfl⟩
    refine ⟨-B,hB.neg,?_⟩
    apply inv_eq_of_mul_eq_one_right
    rw [← upper_add]
    exact Subtype.ext (by change fromBlocks 1 (B + -B) 0 1 = 1; rw [add_neg_cancel,fromBlocks_one])

def n (B : Matrix I I P) (sym : B.IsSymm) : N I P :=
  ⟨upper B sym,B,sym,rfl⟩

theorem n_zero : n (0 : Matrix I I P) isSymm_zero = 1 := Subtype.ext upper_zero

theorem n_add (B C : Matrix I I P) (hb : B.IsSymm) (hc : C.IsSymm) :
    n (B+C) (hb.add hc) = n B hb * n C hc := Subtype.ext (upper_add B C hb hc)

theorem param (g : N I P) : ∃ B : Matrix I I P, ∃ sym : B.IsSymm, g = n B sym := by
  obtain ⟨B,sym,e⟩ := g.property
  exact ⟨B,sym,Subtype.ext e⟩

theorem commute (a b : N I P) : Commute a b := by
  obtain ⟨B,hB,rfl⟩ := param a
  obtain ⟨C,hC,rfl⟩ := param b
  change n _ hB * n _ hC = _
  rw [← n_add,← n_add]
  exact Subtype.ext (Subtype.ext (congrArg (fun X => fromBlocks 1 X 0 1) (add_comm B C)))

def block (a : N I P) := a.val.val.toBlocks₁₂

@[simp] theorem block_n (B : Matrix I I P) (h : B.IsSymm) : block (n B h) = B := rfl

theorem block_one : block (1 : N I P) = 0 := by rw [← n_zero,block_n]

theorem block_mul (a b : N I P) : block (a*b) = block a + block b := by
  obtain ⟨B,hB,rfl⟩ := param a
  obtain ⟨C,hC,rfl⟩ := param b
  rw [← n_add,block_n,block_n,block_n]

theorem block_inj : Function.Injective (block (I := I) (P := P)) := by
  intro a b eq
  obtain ⟨B,hB,rfl⟩ := param a
  obtain ⟨C,hC,rfl⟩ := param b
  rw [block_n,block_n] at eq
  subst C
  rfl

variable {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)

def traceChar (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (D : Matrix I I P) : N I P →* kˣ where
  toFun a := ψ (trace (D * block a))
  map_one' := by rw [block_one,Matrix.mul_zero,trace_zero,Duality.zero add]
  map_mul' a b := by rw [block_mul,Matrix.mul_add,trace_add,add]

noncomputable def pairing (add : ∀ a b, ψ (a+b) = ψ a * ψ b) : Pairing (N (Fin 3) P) ψ where
  shear B := by classical exact if h : B.IsSymm then n B h else 1
  char := traceChar add
  formula := by
    intro M B h
    rw [dite_eq_left h]
    rfl

theorem shear_eq (B : Mat P) (h : B.IsSymm) : (pairing add).shear B = n B h := by
  simp [pairing,h]

theorem onto : ∀ g, ∃ B : Mat P, B.IsSymm ∧ (pairing add).shear B = g := by
  intro g
  obtain ⟨B,h,rfl⟩ := param g
  exact ⟨B,h,shear_eq add B h⟩

variable [TopologicalSpace P] [IsTopologicalRing P]

omit [IsTopologicalRing P] in
theorem continuous_n {X : Type*} [TopologicalSpace X] {f : X → Matrix I I P}
    (cf : Continuous f) (sym : ∀ x, (f x).IsSymm) :
    Continuous (fun x => n (f x) (sym x)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_const.matrix_fromBlocks cf continuous_const continuous_const

theorem continuous_row (i j : Fin 3) :
    Continuous (fun a => (pairing add).shear (row i j a)) := by
  simp_rw [fun a => shear_eq add _ (row_symmetric i j a)]
  apply continuous_n
  have e : (Shear.row i j : P → Mat P) = (fun a : P => a • row i j 1) := by
    funext a
    simp [Shear.row,smul_add,Matrix.smul_single]
  rw [e]
  fun_prop

theorem shrink {t : ℕ} (lim : Tendsto (fun m : ℕ => (t : P)^m) atTop (𝓝 0))
    (g : N I P) : Tendsto (fun m : ℕ => g^(t^m)) atTop (𝓝 1) := by
  obtain ⟨B,h,rfl⟩ := param g
  let f := fun a : P => n (a • B) (h.smul a)
  have cf : Continuous f := continuous_n (by fun_prop) _
  have eq : (fun m : ℕ => n B h ^ (t^m)) = f ∘ (fun m : ℕ => (t : P)^m) := by
    funext m
    apply block_inj
    have pw (r : ℕ) : block (n B h ^ r) = (r : P) • B := by
      induction r with
      | zero => rw [pow_zero,block_one,Nat.cast_zero,zero_smul]
      | succ r ih => rw [pow_succ,block_mul,ih,block_n,Nat.cast_succ,add_smul,one_smul]
    rw [pw,Nat.cast_pow]
    rfl
  have zero : f 0 = 1 := block_inj (by simp [f,block_one])
  rw [eq,← zero]
  exact (cf.tendsto _).comp lim

variable [NeZero (2 : P)]

theorem all_characters (O : Subring P) [CompactSpace O]
    (smooth : IsLocallyConstant ψ) (nt : ∃ y, ψ y ≠ 1)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    {t : P} (ht : t ≠ 0) (lim : Tendsto (fun m : ℕ => t^m) atTop (𝓝 0))
    (χ : N (Fin 3) P →* kˣ) (lc : IsLocallyConstant χ) :
    ∃ M : Mat P, M.IsSymm ∧ χ = traceChar add M := by
  apply matrix_character (pairing add) O smooth add nt conductor ht lim (onto add) _
    (continuous_row add) χ lc
  intro B C hB hC
  rw [shear_eq add _ (hB.add hC),shear_eq add _ hB,shear_eq add _ hC,n_add]

variable {V C : Type*} [AddCommGroup V] [Module k V]
    (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)

theorem nonzero [IsAlgClosed k] (O : Subring P) [CompactSpace O]
    (smooth : IsLocallyConstant ψ) (nt : ∃ y, ψ y ≠ 1)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    (t : ℕ) (ht : (t : P) ≠ 0) (tk : (t : k) ≠ 0)
    (lim : Tendsto (fun m : ℕ => (t : P)^m) atTop (𝓝 0))
    (lc : ∀ v, IsLocallyConstant (fun g => ρ g v))
    (fixed : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (rank : ∀ v : V, ∀ M : Mat P, M.IsSymm →
      Occurs (ρ.comp (N (Fin 3) P).subtype) (traceChar add M) v → M.rank ≤ 1)
    (c : C → P) (reps : ∀ a : P, a ≠ 0 → ∃ l u, u ≠ 0 ∧ a = c l * u^2)
    (x : V) (nz : x ≠ 0) :
    ∃ l, ∃ u : Fin 3 → P, u ≠ 0 ∧
      Occurs (ρ.comp (N (Fin 3) P).subtype) (traceChar add (point (c l) u)) x := by
  let μ := ρ.comp (N (Fin 3) P).subtype
  have sl (v : V) : IsLocallyConstant (fun h => μ h v) :=
    (lc v).comp_continuous continuous_subtype_val
  have low : Low μ (pairing add) := by
    intro χ v freq
    obtain ⟨M,sym,rfl⟩ := all_characters add O smooth nt conductor ht lim χ
      (smooth_of_occurs μ freq (sl v))
    exact ⟨M,sym,rank v M sym freq,rfl⟩
  have no (v : V) (hv : ∀ a, μ a v = v) : v = 0 :=
    fixed v (fixed_by_shears ρ ht lim v (lc v) (fun B h => hv (n B h)))
  exact nonzero_frequency μ (pairing add) add (onto add) (fun a b => (commute a b).map μ)
    (periods_of_smooth μ t tk (shrink lim) sl) low no c reps x nz

end ACSP.Sp
