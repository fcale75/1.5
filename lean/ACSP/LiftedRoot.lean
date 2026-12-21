import ACSP.TorusRelation

/-! # Canonical unipotent and Weyl elements in the circle extension -/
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

def realize (c : localCocycles (GroupSp I K)) : derived (H) →* CircleExtension c :=
  (evaluate c).comp (derived (H)).subtype

omit [CharZero K] in
theorem base_realize (z : derived (H)) : (realize c z).base = projection (H) z :=
  base_word c z.val

def X (t : K) : M := realize c (upperWord i t)
def Y (t : K) : M := realize c (lowerWord i t)
def W (t : Kˣ) : M := realize c (weylWord i t)
def T (t : Kˣ) : M := realize c (torusWord i t)

theorem x_eq (t : K) :
    X i c t = Dilation.lift K upperShear (levi (twiceMatrix I K)) (section₀ c) (param i t) := by
  change evaluate c ⁅FreeGroup.of (levi (twiceMatrix I K)),
    FreeGroup.of (upperShear ((3:K)⁻¹ • param i t))⁆ = _
  rw [map_commutatorElement,evaluate,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
  rfl

theorem y_eq (t : K) :
    Y i c t = section₀ c (swap I 1) * X i c (-t) * (section₀ c (swap I 1))⁻¹ := by
  let g := FreeGroup.of (swap I (1:K))
  change evaluate c (g * (upperWord i (-t)).val * g⁻¹) = _
  rw [map_mul,map_mul,map_inv]
  have h : evaluate c g = section₀ c (swap I 1) := FreeGroup.lift_apply_of
  rw [h]
  rfl

theorem w_eq (a : Kˣ) : W i c a = X i c a.val * Y i c (-a.inv) * X i c a.val := by
  rw [W,weylWord,map_mul,map_mul]
  rfl

theorem t_eq (a : Kˣ) : T i c a = W i c a * W i c (-1) := by
  rw [T,torusWord,map_mul]
  rfl

theorem x_add (s t : K) : X i c (s+t) = X i c s * X i c t := by
  have a : param i (s+t) = param i s + param i t := Subtype.ext (add_smul s t _)
  rw [x_eq,x_eq,x_eq,a]
  exact upperShear_dilation.lift_add K (central c) (projects c) _ _

theorem y_add (s t : K) : Y i c (s+t) = Y i c s * Y i c t := by
  rw [y_eq,y_eq,y_eq,neg_add,x_add]
  group

theorem x_inv (t : K) : X i c (-t) = (X i c t)⁻¹ := by
  have one : X i c 0 = 1 := mul_left_cancel (a := X i c 0)
    (by rw [← x_add,add_zero,mul_one])
  apply eq_inv_of_mul_eq_one_left
  rw [← x_add,neg_add_cancel,one]

theorem y_inv (t : K) : Y i c (-t) = (Y i c t)⁻¹ := by
  rw [y_eq,y_eq,x_inv i c (-t),_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,mul_assoc]

theorem w_inv (t : Kˣ) : W i c (-t) = (W i c t)⁻¹ := by
  rw [w_eq,w_eq,Units.val_neg,show (-t).inv = -t.inv by rfl,x_inv,y_inv i c (-t.inv),
    _root_.mul_inv_rev,_root_.mul_inv_rev,mul_assoc]

theorem t_one : T i c 1 = 1 := by rw [t_eq,w_inv,mul_inv_cancel]

end RankOne

end
end ACSP.Sp

