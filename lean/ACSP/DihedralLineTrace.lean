import ACSP.DihedralQuaternionBasis

/-! # Quaternionic trace under restriction of scalars

Suppose U and V are D-linear and U ∘ V is right multiplication by y
on the quaternion algebra over F. Then the sum of the real parts
of the diagonal entries of V ∘ U equals the field trace of Re(y).
-/
namespace ACSP.Hermitian.Trace
open NumberField Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D E : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    (R : QuaternionModel ℚ D) (B : QuaternionModel F E)
local notation "ι" => algebraMap ℚ F
local notation "d₀" => algebraMap ℚ D
local notation "e₀" => algebraMap F E

theorem real_cycle (x y : D) :
    R.vector.symm (x*y) 0 = R.vector.symm (y*x) 0 := by
  change (R.equiv (x*y)).re = (R.equiv (y*x)).re
  rw [map_mul,map_mul,re_mul,re_mul]
  ring

variable {R B} (M : BaseChange R B) {J : Type} [Fintype J]
    (U : (J → D) →+ E) (V : E →+ (J → D))
    (linU : ∀ a : D, ∀ z, U (a • z) = embed M a * U z)
    (linV : ∀ a : D, ∀ z, V (embed M a * z) = a • V z)
    (y : E) (proj : ∀ z, U (V z) = z * y)

include linU linV proj in
theorem real_line_trace :
    ∑ j, R.vector.symm (V (U (Pi.basisFun D J j)) j) 0 =
      Algebra.trace ℚ F (B.equiv y).re := by
  classical
  let b := integralBasis F
  let e := Pi.basisFun D J
  let c := fun i => component R B (b.coord i)
  let z := fun i => V (e₀ (b i))
  have contract (i) : ∑ j, z i j * c i (U (e j)) = c i (e₀ (b i) * y) := by
    have h (j) : z i j * c i (U (e j)) = c i (U (z i j • e j)) := by
      rw [linU]
      exact (component_mul _ M _ _).symm
    simp_rw [h]
    rw [← map_sum,← map_sum]
    have exp : ∑ j, z i j • e j = z i := by
      funext j
      simp [e,Finset.sum_apply,Pi.basisFun_apply,Pi.single_apply,mul_ite]
    rw [exp,show U (z i) = e₀ (b i) * y from proj _]
  have diag (j) :
      R.vector.symm (V (U (e j)) j) 0 =
        ∑ i, R.vector.symm (z i j * c i (U (e j))) 0 := by
    conv_lhs => rw [← expand_component M b (U (e j)),map_sum,Finset.sum_apply,
      map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [linV,Pi.smul_apply,smul_eq_mul,real_cycle]
  rw [Algebra.trace_eq_matrix_trace b,Matrix.trace]
  change ∑ j, R.vector.symm (V (U (e j)) j) 0 = _
  simp_rw [diag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_apply,← map_sum,contract,Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul]
  change (R.equiv (component R B (b.coord i) _)).re = _
  rw [component_coordinates,← Algebra.smul_def,map_smul]
  change b.coord i (b i * (B.equiv y).re) = _
  rw [mul_comm]
  rfl

end
end ACSP.Hermitian.Trace
