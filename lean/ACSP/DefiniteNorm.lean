import ACSP.PlanePosition

/-!
# The norm input for the two positive coordinates

For a totally definite algebra the nonzero sum of two norms is
positive at every real embedding. Apply the global reduced norm
theorem to its inverse. Only the surjectivity assertion of that
theorem is used here.
-/
namespace ACSP.Hermitian.QuaternionModel
open QuaternionAlgebra
open scoped Quaternion
noncomputable section

variable {F D : Type} [Field F] [DivisionRing D] [Algebra F D] [StarRing D]
    (B : QuaternionModel F D)

def definite : Prop := ∀ σ : F →+* ℝ, σ B.a < 0 ∧ σ B.b < 0

def nrd (x : D) : F := (B.equiv x * star (B.equiv x)).re

theorem nrd_scalar (x : D) : algebraMap F D (B.nrd x) = x * star x := by
  apply B.equiv.injective
  rw [B.equiv.commutes,map_mul,B.conj]
  exact (mul_star_eq_coe _).symm

theorem nrd_formula (x : D) :
    B.nrd x = (B.equiv x).re^2 + (-B.a) * (B.equiv x).imI^2 +
      (-B.b) * (B.equiv x).imJ^2 + (-B.a) * (-B.b) * (B.equiv x).imK^2 := by
  simp only [nrd,QuaternionAlgebra.re_mul,re_star,imI_star,imJ_star,imK_star]
  ring

theorem nrd_nonneg (h : B.definite) (x : D) (σ : F →+* ℝ) : 0 ≤ σ (B.nrd x) := by
  have a := neg_pos.mpr (h σ).1
  have b := neg_pos.mpr (h σ).2
  rw [nrd_formula]
  simp only [map_add,map_mul,map_neg,map_pow]
  positivity

/-- Surjectivity in the Hasse–Schilling–Maass norm theorem for a totally definite algebra. -/
def NormTheorem : Prop :=
  ∀ a : F, a ≠ 0 → (∀ σ : F →+* ℝ, 0 < σ a) → ∃ u : D, B.nrd u = a

theorem sum_norms (h : B.definite) (norm : B.NormTheorem) : SumOfNorms D := by
  intro x y nz
  let a := B.nrd x + B.nrd y
  have eq : algebraMap F D a = x * star x + y * star y := by
    unfold a
    rw [map_add,nrd_scalar,nrd_scalar]
  have na : a ≠ 0 := by
    intro e
    rw [← eq,e,map_zero] at nz
    exact nz rfl
  have pos (σ : F →+* ℝ) : 0 < σ a⁻¹ := by
    rw [map_inv₀]
    apply inv_pos.mpr
    apply lt_of_le_of_ne _ ((map_ne_zero σ).mpr na).symm
    unfold a
    rw [map_add]
    exact add_nonneg (B.nrd_nonneg h _ _) (B.nrd_nonneg h _ _)
  obtain ⟨u,hu⟩ := norm a⁻¹ (inv_ne_zero na) pos
  refine ⟨u,?_⟩
  rw [← eq,← Algebra.commutes a u,mul_assoc,← B.nrd_scalar,hu,← map_mul,
    mul_inv_cancel₀ na,map_one]

end
end ACSP.Hermitian.QuaternionModel
