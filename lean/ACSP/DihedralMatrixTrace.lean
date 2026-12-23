import ACSP.DihedralLineTrace
import ACSP.DihedralChangeEntries

/-! # Real trace of the extended matrix is the field trace of the original -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Hermitian Hermitian.QuaternionModel Hermitian.Trace
open Hermitian.ScalarPoints.Equations
open scoped NumberField.AdeleRing TensorProduct
noncomputable section
variable {F D E I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    {R : QuaternionModel ℚ D} {B : QuaternionModel F E}
    [Fintype I] [Fintype J] (M : BaseChange R B)
    (u : (J → D) →+ (I → E)) (v : (I → E) →+ (J → D))
    (linU : ∀ a : D, ∀ z, u (a • z) = embed M a • u z)
    (linV : ∀ a : D, ∀ z, v (embed M a • z) = a • v z)
    (proj : ∀ x, u (v x) = x)

def realTrace {K : Type} [AddCommMonoid K] (z : Vars I → K) : K :=
  ∑ i, z (false,i,i,0)

include linU linV proj in
theorem realTrace_change (z : Vars I → F) :
    realTrace (changeEntries B R u v z) = Algebra.trace ℚ F (realTrace z) := by
  let U (i : I) : (J → D) →+ E := (Pi.evalAddMonoidHom _ i).comp u
  let y (i l : I) := B.vector (fun k => z (false,i,l,k))
  let V (i : I) : E →+ (J → D) := {
    toFun := fun x => v (x • y i)
    map_zero' := by simp
    map_add' := by intro x y; rw [add_smul,map_add] }
  have tr (i : I) : ∑ j, R.vector.symm (V i (U i (Pi.basisFun D J j)) j) 0 =
      Algebra.trace ℚ F (z (false,i,i,0)) := by
    have c : z (false,i,i,0) = (B.equiv (y i i)).re :=
      (congrFun (B.vector.symm_apply_apply (fun k => z (false,i,i,k))) 0).symm
    rw [c]
    apply real_line_trace M (U i) (V i)
    · intro a x; exact congrFun (linU a x) i
    · intro a x
      change v ((embed M a * x) • y i) = a • v (x • y i)
      rw [mul_smul,linV]
    · intro x; exact congrFun (proj (x • y i)) i
  unfold realTrace
  rw [map_sum]
  simp_rw [← tr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let x := Pi.basisFun D J j
  have sum : matrixAction B false (u x) z = ∑ i, U i x • y i := by
    funext l
    rw [Finset.sum_apply]
    rfl
  change R.vector.symm (v (matrixAction B false (u x) z) j) 0 = _
  rw [sum,map_sum,Finset.sum_apply,map_sum,Finset.sum_apply]
  rfl

end
end ACSP.Arithmetic.Dihedral
