import ACSP.MilnorExtension

/-! # Coordinates of the two root lifts and the Weyl element in the algebraic extension -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]
open Matrix Sp Kubota
local notation "G" => GroupSp (Fin 1) K
local notation "o₀" => (0 : Fin 1)
open Kernel.Relations
open scoped commutatorElement
local notation "p" => planeLaw K
local notation "ix" => (0 : Fin 1)


theorem swap_factor (t : K) : (p).c (RankOne.y o₀ t) (Sp.swap (Fin 1) 1) = 0 := by
  have z : C (Sp.swap (Fin 1) (1:K)) = 1 := by simp [C,swap_matrix one_ne_zero]
  have a : A (Sp.swap (Fin 1) (1:K)) = 0 := by simp [A,swap_matrix one_ne_zero]
  have d : D (RankOne.y o₀ t) = 1 := by
    change (1 : Matrix (Fin 1) (Fin 1) K) 0 0 = 1
    simp
  have u : C (RankOne.y o₀ t * Sp.swap (Fin 1) 1) = 1 := by rw [C_mul,a,d,z]; simp
  apply ratio_right
  apply Units.ext
  rw [X_lower (z.trans_ne one_ne_zero),X_lower (u.trans_ne one_ne_zero),z,u]

theorem double_x (t s : K) (g : G) :
    (p).c (RankOne.x o₀ t * RankOne.x o₀ s) g = 0 := by
  apply ratio_right
  rw [mul_assoc,left_upper (x_upper _),left_upper (x_upper _),x_entry,x_entry,one_mul,one_mul]

variable [CharZero K]
open Sp.RankOne

theorem read_upper (t : K) : (p).read (upperWord o₀ t).val = 0 := by
  let u := FreeGroup.of (levi (twiceMatrix (Fin 1) K))
  let v := FreeGroup.of (x o₀ (t/3))
  have e : (upperWord o₀ t).val * v * u = u*v := by
    have sc : (3:K)⁻¹ • param o₀ t = param o₀ (t/3) := by
      apply Subtype.ext
      change (3:K)⁻¹ • t • ReflectionRoot.first o₀ = (t/3) • ReflectionRoot.first o₀
      rw [smul_smul,div_eq_mul_inv,mul_comm]
    change ⁅u, FreeGroup.of (upperShear ((3:K)⁻¹ • param o₀ t))⁆ * v * u = _
    rw [sc]
    change ⁅u,v⁆ * v * u = _
    rw [commutatorElement_def,inv_mul_cancel_right,inv_mul_cancel_right]
  have w := congrArg (p).read e
  have hu : value (G) (upperWord o₀ t).val = x o₀ t := upper_value _ _
  have hv : value (G) v = x o₀ (t/3) := value_on _
  rw [Law.read_mul,Law.read_mul,Law.read_mul,map_mul,hu,hv,
    plane_left_x,double_x,plane_right_x] at w
  rw [sub_zero,sub_zero,sub_zero,add_assoc,add_comm ((p).read u)] at w
  exact add_right_cancel (w.trans (zero_add _).symm)

theorem read_lower (t : K) : (p).read (lowerWord o₀ t).val = 0 := by
  let u := FreeGroup.of (Sp.swap (Fin 1) (1:K))
  have e : (lowerWord o₀ t).val * u = u * (upperWord o₀ (-t)).val :=
    inv_mul_cancel_right _ _
  have z := congrArg (p).read e
  have l : value (G) (lowerWord o₀ t).val = y o₀ t := lower_value _ _
  have a : value (G) (upperWord o₀ (-t)).val = x o₀ (-t) := upper_value _ _
  rw [Law.read_mul,Law.read_mul,l,a,show value (G) u = Sp.swap (Fin 1) (1:K) from value_on _,
    swap_factor,plane_right_x,read_upper,add_zero,sub_zero,sub_zero] at z
  exact add_right_cancel (z.trans (zero_add _).symm)

theorem read_weyl (a : Kˣ) : (p).read (weylWord o₀ a).val = 0 := by
  have e : value (G) (upperWord o₀ a.val).val = x o₀ a.val := upper_value _ _
  rw [weylWord,Subgroup.coe_mul,Subgroup.coe_mul,Law.read_mul,Law.read_mul,
    read_upper,read_lower,e,plane_left_x,plane_right_x,zero_add,sub_zero,add_zero,sub_zero]

theorem read_torus (a : Kˣ) :
    (p).read (torusWord o₀ a).val = -Milnor.symbol (-1) a := by
  have e (b : Kˣ) : value (G) (weylWord o₀ b).val = w o₀ b := weyl_value _ _
  rw [torusWord,Subgroup.coe_mul,Law.read_mul,read_weyl,read_weyl,e,e,plane_weyl,zero_add,zero_sub]

theorem read_relation (a b : Kˣ) : (p).read (RankOne.relation o₀ a b).val.val = Milnor.symbol a b := by
  let z := RankOne.relation o₀ a b
  have e : z.val.val * (torusWord o₀ (a*b)).val = (torusWord o₀ a).val * (torusWord o₀ b).val :=
    inv_mul_cancel_right _ _
  have h := congrArg (p).read e
  have tor (u : Kˣ) : value (G) (torusWord o₀ u).val = RankOne.h o₀ u := torus_value _ _
  rw [Law.read_mul,Law.read_mul,show value (G) z.val.val = 1 from z.property,
    Law.left,sub_zero,tor,tor,read_torus,read_torus,read_torus,plane_torus,symbol_right] at h
  change (p).read z.val.val = _
  rw [eq_sub_of_add_eq h]
  abel

end
end ACSP.Milnor
