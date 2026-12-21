import ACSP.Siegel
import ACSP.Essential

/-!
# The Siegel Levi and transport of the actual twisted quotients

The column parameter changes by transpose on precomposing a frequency
with conjugation. The vector is then translated by the inverse Levi
element. This determines the order of the two actions.
-/
namespace ACSP.Sp
open Matrix Shear Frequency
open scoped Matrix

variable {P I k V : Type*} [Field P] [Fintype I] [DecidableEq I]
    [Field k] [AddCommGroup V] [Module k V]

def levi : GL I P →* GroupSp I P where
  toFun A := ⟨fromBlocks A.val 0 0 A.invᵀ,by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [← transpose_mul]⟩
  map_one' := by
    apply Subtype.ext
    change fromBlocks (1 : Matrix I I P) 0 0 (1 : Matrix I I P)ᵀ = 1
    rw [transpose_one,fromBlocks_one]
  map_mul' A B := by
    apply Subtype.ext
    change fromBlocks (A.val*B.val) 0 0 (B.inv*A.inv)ᵀ =
      fromBlocks A.val 0 0 A.invᵀ * fromBlocks B.val 0 0 B.invᵀ
    simp [fromBlocks_multiply]

theorem conjugate_param (A : GL I P) (B : Matrix I I P) (h : B.IsSymm) :
    (A.val * B * A.valᵀ).IsSymm := by
  rw [Matrix.IsSymm,transpose_mul,transpose_mul,h.eq,transpose_transpose,Matrix.mul_assoc]

theorem levi_shear (A : GL I P) (B : Matrix I I P) (h : B.IsSymm) :
    levi A * upper B h =
      upper (A.val * B * A.valᵀ) (conjugate_param A B h) * levi A := by
  apply Subtype.ext
  change fromBlocks A.val 0 0 A.invᵀ * fromBlocks 1 B 0 1 =
    fromBlocks 1 (A.val * B * A.valᵀ) 0 1 * fromBlocks A.val 0 0 A.invᵀ
  have e : A.valᵀ * A.invᵀ = 1 := by rw [← transpose_mul,A.inv_val,transpose_one]
  simp only [fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,
    Matrix.mul_one,zero_add,add_zero,Matrix.mul_assoc,e]

theorem transitive {x y : I → P} (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ A : GL I P, A.valᵀ *ᵥ x = y := by
  obtain ⟨f,eq⟩ := Weil.move P nx ny
  let B := LinearMap.toMatrix' f.toLinearMap
  have unit : IsUnit B := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro a b e
    unfold B at e
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at e
    exact f.injective e)
  obtain ⟨A,ha⟩ := B.isUnit_transpose.mpr unit
  refine ⟨A,?_⟩
  rw [ha,transpose_transpose]
  exact (LinearMap.toMatrix'_mulVec f.toLinearMap x).trans eq

theorem point_change (A : GL (Fin 3) P) (c : P) (u : Fin 3 → P) :
    A.valᵀ * point c u * A.val = point c (A.valᵀ *ᵥ u) := by
  have eq (z : Fin 3 → P) : point c z = c • vecMulVec z z := by
    ext i j
    simp [point,vecMulVec_apply,mul_assoc]
  rw [eq,eq,Matrix.mul_smul,Matrix.smul_mul,mul_vecMulVec,vecMulVec_mul,mulVec_transpose]

variable {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)

def freq (M : Mat P) (x : V) : Prop :=
  Occurs (ρ.comp (N (Fin 3) P).subtype) (traceChar add M) x

theorem transport {M : Mat P} {x : V} (h : freq add ρ M x) (A : GL (Fin 3) P) :
    freq add ρ (A.valᵀ * M * A.val) (ρ (levi A)⁻¹ x) := by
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
    LinearEquiv.mul_apply,← trace_change]
  exact eq (n _ (conjugate_param A B hB)) _

theorem axis_frequency {c : P} {u : Fin 3 → P} (nu : u ≠ 0) {x : V}
    (h : freq add ρ (point c u) x) :
    ∃ y, freq add ρ (single 0 0 c) y := by
  let e : Fin 3 → P := Pi.single 0 1
  have ne : e ≠ 0 := fun z => (one_ne_zero (α := P)) (by simpa [e] using congrFun z 0)
  obtain ⟨A,move⟩ := transitive nu ne
  have h' := transport add ρ h A
  have eq : point c e = single 0 0 c := by
    ext i j
    simp only [point,of_apply,e,Pi.single_apply,single_apply]
    split_ifs <;> grind
  rw [point_change,move,eq] at h'
  exact ⟨_,h'⟩

end ACSP.Sp
