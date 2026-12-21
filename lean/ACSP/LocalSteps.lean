import ACSP.QuaternionPivot
import ACSP.NormAxis

/-! # Generation by elementary isometries over any quaternion algebra -/
namespace ACSP.Hermitian
open Module QuaternionModel
noncomputable section
variable {F A V I : Type} [Field F] [Ring A] [StarRing A] [Algebra F A]
    [AddCommGroup V] [Module A V] {H : Form A V} {S : Subgroup H.group}

def Form.Parameter.element {w : V} {a c : A} (h : H.Parameter w a c) : H.group :=
  ⟨Form.isometry h,Form.preserves h⟩

theorem Form.Parameter.apply {w : V} {a c : A} (h : H.Parameter w a c) (v : V) :
    h.element.val v = v - (H.h v w * c) • w := rfl

def HasSteps (S : Subgroup H.group) : Prop :=
  ∀ w : V, ∀ a c, ∀ e : H.Parameter w a c, e.element ∈ S

theorem HasSteps.step (h : HasSteps S) {u v : V} (len : H.h u u = H.h v v)
    (unit : IsUnit (H.h u (u-v))) :
    ∃ g ∈ S, g.val u = v ∧ ∀ z, H.h z u = 0 → H.h z v = 0 → g.val z = z := by
  have e : H.Parameter (u-v) (H.h u (u-v)) unit.unit.inv := by
    refine ⟨?_,unit.unit.inv_val,unit.unit.val_inv⟩
    rw [← H.symm,H.sub_left,H.sub_right,H.sub_left,H.sub_right,len]
    abel
  refine ⟨_,h _ _ _ e,?_,fun z zu zv => ?_⟩
  · rw [e.apply,e.right,one_smul,sub_sub_cancel]
  rw [e.apply,H.sub_right,zu,zv,sub_zero,zero_mul,zero_smul,sub_zero]

variable [CharZero A] (C : QuaternionModel F A)
include C in
theorem HasSteps.carry (h : HasSteps S) {u v : V} {d : Fˣ}
    (hu : H.h u u = algebraMap F A d.val) (hv : H.h v v = algebraMap F A d.val) :
    ∃ g ∈ S, g.val u = v ∧ ∀ z, H.h z u = 0 → H.h z v = 0 → g.val z = z := by
  let b := algebraMap F A d.val
  let t := H.h u v * algebraMap F A d.inv
  have mult : t * b = H.h u v := by
    unfold t b
    rw [mul_assoc,← map_mul,Units.inv_val,map_one,mul_one]
  have unit : IsUnit b := d.isUnit.map _
  rcases C.pivot t with good|⟨r,nr,ur,tr⟩
  · apply h.step (hu.trans hv.symm)
    rw [H.sub_right,hu,← mult]
    simpa only [sub_mul,one_mul] using good.mul unit
  have hr : H.h (r • v) (r • v) = algebraMap F A d.val := by
    rw [H.mul,H.mul_right,hv,← mul_assoc,← Algebra.commutes,mul_assoc,nr,mul_one]
  have first : IsUnit (H.h u (u-r • v)) := by
    rw [H.sub_right,H.mul_right,hu,← mult,mul_assoc,Algebra.commutes d.val (star r),← mul_assoc]
    simpa only [sub_mul,one_mul] using tr.mul unit
  have second : IsUnit (H.h (r • v) (r • v - v)) := by
    rw [H.sub_right,hr,H.mul,hv]
    simpa only [sub_mul,one_mul] using ur.mul unit
  obtain ⟨g,hg,eg,fg⟩ := h.step (hu.trans hr.symm) first
  obtain ⟨k,hk,ek,fk⟩ := h.step (hr.trans hv.symm) second
  refine ⟨k*g,S.mul_mem hk hg,?_,fun z zu zv => ?_⟩
  · rw [Subgroup.coe_mul,LinearEquiv.mul_apply,eg,ek]
  have zr : H.h z (r • v) = 0 := by rw [H.mul_right,zv,zero_mul]
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,fg z zu zr,fk z zr zv]

variable [Fintype I] [DecidableEq I] {C} {d : I → Fˣ}
local notation "b" => Pi.basisFun A I

theorem HasSteps.full {S : Subgroup (C.hermitian d).group} (h : HasSteps S) : S = ⊤ := by
  have correct (J : Finset I) (g : (C.hermitian d).group) :
      ∃ k ∈ S, ∀ i ∈ J, k.val (g.val ((b) i)) = (b) i := by
    induction J using Finset.induction_on with
    | empty => exact ⟨1,S.one_mem,by simp⟩
    | @insert i J hi ih =>
      obtain ⟨k,hk,ek⟩ := ih
      let f := k*g
      have len : (C.hermitian d).h ((b) i) ((b) i) = algebraMap F A (d i).val := by
        rw [pair_axis,Pi.basisFun_apply,Pi.single_eq_same,one_mul]
      obtain ⟨m,hm,em,fm⟩ := h.carry C ((f.property _ _).trans len) len
      refine ⟨m*k,S.mul_mem hm hk,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact em
      have ne : i ≠ j := fun eq => hi (eq.symm ▸ hj)
      have ji : (C.hermitian d).h ((b) j) ((b) i) = 0 := by
        rw [pair_axis,Pi.basisFun_apply,Pi.single_eq_of_ne ne,zero_mul]
      have fj : f.val ((b) j) = (b) j := ek j hj
      have jf := f.property ((b) j) ((b) i)
      rw [fj,ji] at jf
      rw [Subgroup.coe_mul,LinearEquiv.mul_apply,ek _ hj,fm _ jf ji]
  apply top_unique
  intro g _
  obtain ⟨k,hk,e⟩ := correct Finset.univ g
  have id : k * g = 1 := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply (b).ext
    exact fun i => e i (Finset.mem_univ _)
  rw [eq_inv_of_mul_eq_one_right id]
  exact S.inv_mem hk

end
end ACSP.Hermitian
