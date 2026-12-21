import ACSP.RealQuaternionNorm
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # A real bilinear form preserved by quaternionic isometries -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module RealIsometries
noncomputable section
variable {D I : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [Fintype I] (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "H" => B.hermitian d

def realPair : LinearMap.BilinForm ℝ (I → D) :=
  LinearMap.mk₂ ℝ (fun x y => B.vector.symm ((H).h x y) 0)
    (by intros; rw [Form.add,map_add,Pi.add_apply])
    (by
      intro r x y
      have e : r • x = algebraMap ℝ D r • x := by funext i; exact Algebra.smul_def _ _
      rw [e,Form.mul,← Algebra.smul_def,map_smul,Pi.smul_apply])
    (by intros; rw [Form.add_right,map_add,Pi.add_apply])
    (by
      intro r x y
      have e : r • y = algebraMap ℝ D r • y := by funext i; exact Algebra.smul_def _ _
      rw [e,Form.mul_right,B.star_scalar,← Algebra.commutes,← Algebra.smul_def,map_smul,Pi.smul_apply])

theorem separates (ha : B.a < 0) (hb : B.b < 0) (x : I → D)
    (h : ∀ y, realPair B d x y = 0) : x = 0 := by
  classical
  funext i
  by_contra ne
  have a := h (x i • Pi.basisFun D I i)
  change B.vector.symm ((H).h x (x i • Pi.basisFun D I i)) 0 = 0 at a
  rw [Form.mul_right,pair_axis,← Algebra.commutes,mul_assoc,← Algebra.smul_def,
    map_smul,Pi.smul_apply,smul_eq_mul] at a
  exact (mul_ne_zero (d i).ne_zero (norm_positive B ha hb _ ne).ne') a

theorem determinant {K : Type} [Fintype K] [DecidableEq K]
    (p : LinearMap.BilinForm ℝ (K → ℝ)) (sep : ∀ x, (∀ y, p x y = 0) → x = 0)
    (f : (K → ℝ) →ₗ[ℝ] (K → ℝ)) (h : ∀ x y, p (f x) (f y) = p x y) :
    |f.det| = 1 := by
  let b := Pi.basisFun ℝ K
  have eq : p.comp f f = p := LinearMap.ext fun x => LinearMap.ext (h x)
  have nz : (LinearMap.BilinForm.toMatrix b p).det ≠ 0 :=
    Matrix.separatingLeft_iff_det_ne_zero.mp
      ((LinearMap.BilinForm.separatingLeft_toMatrix_iff b).mpr (fun x => sep x))
  have a := congrArg (fun q => (LinearMap.BilinForm.toMatrix b q).det) eq
  simp only [LinearMap.BilinForm.toMatrix_comp b b,Matrix.det_mul,Matrix.det_transpose,
    LinearMap.det_toMatrix] at a
  have sqr : f.det ^ 2 = 1 := by
    apply mul_right_cancel₀ nz
    rw [one_mul,sq,mul_right_comm]
    exact a
  rcases sq_eq_one_iff.mp sqr with a|a <;> simp [a]

end
end ACSP.Arithmetic.IntegralRows
