import ACSP.PlaneConjugation

/-! # A commutator expression using only one plane -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

def twoUnit (K : Type) [Field K] [CharZero K] : Kˣ := Units.mk0 2 (by norm_num)

theorem proj_x (t : K) : proj (X i c t) = x i t :=
  (base_realize c _).trans (upper_value i t)

theorem proj_y (t : K) : proj (Y i c t) = y i t :=
  (base_realize c _).trans (lower_value i t)

theorem proj_w (a : Kˣ) : proj (W i c a) = w i a :=
  (base_realize c _).trans (weyl_value i a)

theorem proj_t (a : Kˣ) : proj (T i c a) = h i a := torus_base i c a

theorem global_comm (t : K) :
    X i c t = ⁅section₀ c (levi (twiceMatrix I K)),section₀ c (x i (t/3))⁆ := by
  have e : (3:K)⁻¹ • param i t = param i (t/3) := by
    apply Subtype.ext
    change (3:K)⁻¹ • t • ReflectionRoot.first i = (t/3) • ReflectionRoot.first i
    rw [smul_smul,div_eq_mul_inv,mul_comm]
  rw [x_eq,Dilation.lift,e]
  rfl

theorem torus_x (a : Kˣ) (t : K) :
    T i c a * X i c t * (T i c a)⁻¹ = X i c (a.val^2*t) := by
  have h := plane_commutes i a (twoUnit K) (twiceMatrix I K) twice_matrix
  rw [global_comm,global_comm,conjugate_commutatorElement]
  apply commutator_lifts (central c)
  · rw [map_mul,map_mul,map_inv,proj_t,projects,h.eq,mul_inv_cancel_right]
  rw [map_mul,map_mul,map_inv,proj_t,projects,projects,h_x,mul_div_assoc]

theorem plane_comm (t : K) :
    X i c t = ⁅T i c (twoUnit K),X i c (t/3)⁆ := by
  rw [commutatorElement_def,torus_x,← x_inv,← x_add]
  congr 1
  change t = (2:K)^2*(t/3) + -(t/3)
  ring

theorem weyl_one_x (t : K) :
    W i c 1 * X i c t * (W i c 1)⁻¹ = Y i c (-t) := by
  rw [y_eq,neg_neg,plane_comm,conjugate_commutatorElement,conjugate_commutatorElement]
  apply commutator_lifts (central c)
  · rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,proj_w,proj_t,projects,w_one_h,swap_h]
  rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,proj_w,proj_x,projects,w_one_x]
  exact (show swap I (1:K) * x i (t/3) * (swap I 1)⁻¹ = y i (-(t/3)) by
    simpa only [neg_neg] using conjugate_x i (-(t/3))).symm

end RankOne

end
end ACSP.Sp

