import ACSP.ExtendSpecial
import Mathlib.Algebra.Star.Unitary

/-!
# The norm-one group on a coordinate line

With the left-module convention a norm-one quaternion acts on the
chosen coordinate by right multiplication by its inverse. Every
isometry fixing the basis vector commutes with this action.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section
variable {F D I : Type*} [Field F] [Ring D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ) (i : I)

def axisMap (u : unitary D) : (I → D) →ₗ[D] (I → D) where
  toFun x j := if j = i then x j * star u.val else x j
  map_add' x y := by funext j; by_cases h : j = i <;> simp [h,add_mul]
  map_smul' a x := by funext j; by_cases h : j = i <;> simp [h,mul_assoc]

omit [Fintype I] in
theorem axis_mul (u v : unitary D) :
    (axisMap i u).comp (axisMap i v) = axisMap i (u*v) := by
  ext x j
  by_cases h : j = i <;> simp [axisMap,h,mul_assoc]

omit [Fintype I] in
theorem axis_one : axisMap (D := D) i 1 = LinearMap.id := by
  ext x j
  simp [axisMap]

theorem axis_preserves (u : unitary D) (x y : I → D) :
    (B.hermitian d).h (axisMap i u x) (axisMap i u y) = (B.hermitian d).h x y := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    let a := algebraMap F D (d i).val
    have e : star u.val * a = a * star u.val := (Algebra.commutes _ _).symm
    change axisMap i u x i * a * star (axisMap i u y i) = _
    simp only [axisMap,LinearMap.coe_mk,AddHom.coe_mk,ite_true,star_mul,star_star]
    rw [mul_assoc (x i) (star u.val),e]
    rw [mul_assoc (x i),mul_assoc a,← mul_assoc (star u.val),Unitary.coe_star_mul_self,one_mul,
      ← mul_assoc]
  simp [axisMap,h]

def axis : unitary D →* (B.hermitian d).group where
  toFun u := ⟨LinearEquiv.ofLinearMap (axisMap i u) (axisMap i u⁻¹)
    (by rw [axis_mul,mul_inv_cancel,axis_one]) (by rw [axis_mul,inv_mul_cancel,axis_one]),
    B.axis_preserves d i u⟩
  map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (axis_one i))
  map_mul' u v := Subtype.ext (LinearEquiv.toLinearMap_injective (axis_mul i u v).symm)

theorem axis_apply (u : unitary D) (x : I → D) (j : I) :
    (B.axis d i u).val x j = if j = i then x j * star u.val else x j := rfl

theorem axis_injective : Function.Injective (B.axis d i) := by
  intro u v h
  have e := congrArg (fun g : (B.hermitian d).group => g.val (fun _ => 1) i) h
  simp only [axis_apply,ite_true,one_mul] at e
  exact Subtype.ext (star_injective e)

theorem axis_formula (u : unitary D) (x : I → D) :
    (B.axis d i u).val x = x + (x i * star u.val - x i) • Pi.basisFun D I i := by
  funext j
  by_cases h : j = i
  · subst j; simp [axis_apply,Pi.basisFun_apply]
  simp [axis_apply,h,Pi.basisFun_apply]

theorem pair_axis (x : I → D) :
    (B.hermitian d).h x (Pi.basisFun D I i) = x i * algebraMap F D (d i).val := by
  unfold hermitian
  apply Eq.trans (Finset.sum_eq_single i _ _)
  · simp [Pi.basisFun_apply]
  · intro j _ h
    simp [Pi.basisFun_apply,h]
  · simp

theorem axis_commute (u : unitary D) (g : (B.hermitian d).group)
    (fix : g.val (Pi.basisFun D I i) = Pi.basisFun D I i) : Commute (B.axis d i u) g := by
  change B.axis d i u * g = g * B.axis d i u
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have h := g.property x (Pi.basisFun D I i)
  rw [fix,pair_axis,pair_axis] at h
  have eq : g.val x i = x i := ((d i).isUnit.map (algebraMap F D)).mul_left_inj.mp h
  change (B.axis d i u).val (g.val x) = g.val ((B.axis d i u).val x)
  rw [axis_formula,axis_formula,map_add,map_smul,fix,eq]

end
end ACSP.Hermitian.QuaternionModel
