import ACSP.KubotaGenerators
import ACSP.KubotaBorel
import ACSP.PlaneDilation

/-! # The torus relation for the Kubota extension -/
namespace ACSP.Kubota
noncomputable section
open Hecke QuadraticForms
variable {K : Type} [Field K]

open Matrix Sp
local notation "G" => GroupSp (Fin 1) K
local notation "i₀" => (Sum.inl 0 : Fin 1 ⊕ Fin 1)
local notation "i₁" => (Sum.inr 0 : Fin 1 ⊕ Fin 1)
open Sp.RankOne
local notation "o₀" => (0 : Fin 1)
open Kernel Kernel.CircleExtension Kernel.Relations
variable [CharZero K] [MeasurableSpace (GroupSp (Fin 1) K)]
variable (c : localCocycles (GroupSp (Fin 1) K))
    (hc : ∀ u v, c.val (u,v) = angle (cocycle u v))
include hc

omit [CharZero K] in
theorem lift_two (u : FreeGroup (GroupSp (Fin 1) K)) :
    (evaluate c u).coord + (evaluate c u).coord = 0 := by
  have e : c+c = 0 := by
    apply Subtype.ext
    funext p
    change c.val (p.1,p.2) + c.val (p.1,p.2) = 0
    rw [hc,← angle_mul,cancel_sign,angle_one]
  rw [← coord_add,e]
  have z := coord_add (0 : localCocycles (G)) 0 u
  rw [zero_add] at z
  exact (add_left_cancel (z.symm.trans (add_zero _).symm))

theorem upper_coord (t : K) : (RankOne.X o₀ c t).coord = 0 := by
  have e : RankOne.X o₀ c t =
      RankOne.X o₀ c (t/2) * RankOne.X o₀ c (t/2) := by rw [← x_add,add_halves]
  have h : (RankOne.X o₀ c (t/2)).base = x o₀ (t/2) := proj_x _ _ _
  rw [e,coord_mul,h,hc,x_left,angle_one,sub_zero]
  exact lift_two c hc (upperWord o₀ (t/2)).val

theorem lower_coord (t : K) : (Y o₀ c t).coord = 0 := by
  have e : Y o₀ c t = Y o₀ c (t/2) * Y o₀ c (t/2) := by rw [← y_add,add_halves]
  have h : (Y o₀ c (t/2)).base = y o₀ (t/2) := proj_y _ _ _
  rw [e,coord_mul,h,hc,y_double,angle_one,sub_zero]
  exact lift_two c hc (lowerWord o₀ (t/2)).val

theorem weyl_coord (a : Kˣ) : (W o₀ c a).coord = 0 := by
  have h : (RankOne.X o₀ c a.val).base = x o₀ a.val := proj_x _ _ _
  rw [w_eq,coord_mul,coord_mul,upper_coord c hc,lower_coord c hc,h,hc,hc,
    x_left,x_right,angle_one,add_zero,sub_zero,add_zero,sub_zero]

theorem torus_coord (a : Kˣ) : (T o₀ c a).coord = -angle (pair (-1) a) := by
  have h (b : Kˣ) : (W o₀ c b).base = w o₀ b := proj_w _ _ _
  rw [t_eq,coord_mul,weyl_coord c hc,weyl_coord c hc,h,h,hc,weyl_pair,zero_add,zero_sub]

theorem torus_symbol [Bilinear K] (a b : Kˣ) :
    symbol o₀ (QuotientAddGroup.mk' (borelBoundaries (1 : Unit →* G)) c) a b =
      angle (pair a b) := by
  rw [symbol_coord,torus_coord c hc,torus_coord c hc,torus_coord c hc,hc,torus_pair,
    Bilinear.right,angle_mul]
  have e : angle (pair a b) + angle (pair a b) = 0 := by rw [← angle_mul,cancel_sign,angle_one]
  calc
    _ = -angle (pair a b) := by abel
    _ = _ := (neg_eq_of_add_eq_zero_left e)

end
end ACSP.Kubota
