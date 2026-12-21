import ACSP.RealAxisOrbit
import ACSP.FrameFiber

/-! # Reflecting nearby vectors of the same nonzero length -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel LocalIsometry Module Topology Set Filter
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    {I : Type} [Fintype I]
    (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "basis" => Pi.basisFun D I
variable {X : Type} (v : X → I → D) (same : ∀ x y, (B.hermitian d).h (v x) (v x) = (B.hermitian d).h (v y) (v y))

def denom (x y : X) := (H).h (v x) (v x + v y)

include same in
theorem frame_parameter {x y : X} (h : IsUnit (denom B d v x y)) :
    (H).Parameter (v x + v y) (denom B d v x y) (Ring.inverse (denom B d v x y)) := by
  refine ⟨?_,Ring.inverse_mul_cancel _ h,Ring.mul_inverse_cancel _ h⟩
  rw [(H).add,denom,← (H).symm,(H).add_right (v y),(H).add _ _ (v x),same y x,add_comm
    ((H).h (v y) (v x))]

open Classical in
def swing (x y : X) : G :=
  if h : IsUnit (denom B d v x y) then
    (model B d).symm ⟨Form.isometry (frame_parameter B d v same h),
      Form.preserves (frame_parameter B d v same h)⟩
  else 1

theorem swing_apply {x y : X} (h : IsUnit (denom B d v x y)) (w : V) :
    act (swing B d v same x y) w =
      w - ((H).h w (v x + v y) * Ring.inverse (denom B d v x y)) • (v x + v y) := by
  unfold swing
  split
  · rfl
  contradiction

theorem swing_vector {x y : X} (h : IsUnit (denom B d v x y)) :
    act (swing B d v same x y) (v x) = -v y := by
  rw [swing_apply B d v same h,← denom,Ring.mul_inverse_cancel _ h,one_smul]
  abel

theorem swing_fixes {x y : X} {w : V} (a : (H).h w (v x) = 0) (b : (H).h w (v y) = 0) :
    act (swing B d v same x y) w = w := by
  by_cases h : IsUnit (denom B d v x y)
  · rw [swing_apply B d v same h,(H).add_right,a,b,add_zero,zero_mul,zero_smul,sub_zero]
  unfold swing
  split
  · contradiction
  exact act_one _

def turn (x y : X) : G := swing B d v same x y * (swing B d v same x x)⁻¹

theorem turn_same (x : X) : turn B d v same x x = 1 := mul_inv_cancel _

theorem turn_vector {x y : X} (h : IsUnit (denom B d v x y))
    (e : IsUnit (denom B d v x x)) : act (turn B d v same x y) (v x) = v y := by
  have a : act (swing B d v same x x)⁻¹ (v x) = -v x := by
    apply (model B d (swing B d v same x x)).val.injective
    rw [map_neg]
    change act _ (act _ _) = -act _ _
    rw [act_inv,swing_vector B d v same e,neg_neg]
  rw [turn,act_mul,a]
  change (model B d _).val (-v x) = _
  rw [map_neg]
  exact (congrArg Neg.neg (swing_vector B d v same h)).trans (neg_neg _)

theorem turn_fixes {x y : X} {w : V} (a : (H).h w (v x) = 0) (b : (H).h w (v y) = 0) :
    act (turn B d v same x y) w = w := by
  have inv : act (swing B d v same x x)⁻¹ w = w := by
    apply (model B d (swing B d v same x x)).val.injective
    change act _ (act _ _) = act _ _
    rw [act_inv,swing_fixes B d v same a a]
  rw [turn,act_mul,inv,swing_fixes B d v same a b]

end
end ACSP.Arithmetic.RealIsometries
