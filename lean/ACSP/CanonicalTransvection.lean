import ACSP.AxisCentralizer

/-! # Canonical lifts of all transvections -/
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

local notation "V" => Vec I K
local notation "E" => axis i K
local notation "F" => dualAxis i K

open scoped Classical

def liftV (v : V) (a : K) : M :=
  if hv : v = 0 then 1 else
    let g := section₀ c (move_vector (axis_ne i) hv).choose
    g * X i c (-a) * g⁻¹

theorem liftV_zero (a : K) : liftV i c 0 a = 1 := by simp [liftV]

theorem transported {v : V} {g : M} (h : act (proj g) E = v) (a : K) :
    liftV i c v a = g * X i c (-a) * g⁻¹ := by
  have nv : v ≠ 0 := by
    intro e
    have b := act_return (proj g) E
    rw [h,e] at b
    exact axis_ne i (b.symm.trans (mulVec_zero _))
  simp only [liftV,nv,↓reduceDIte]
  let l := section₀ c (move_vector (axis_ne i) nv).choose
  have hl : act (proj l) E = v := (move_vector (axis_ne i) nv).choose_spec
  have f := fix_axis i c (g := g⁻¹*l) (by
    rw [map_mul,map_inv,act_mul,hl,← h,act_return]) (-a)
  change l * X i c (-a) * l⁻¹ = _
  calc
    _ = g * ((g⁻¹*l) * X i c (-a) * (g⁻¹*l)⁻¹) * g⁻¹ := by group
    _ = _ := by rw [f]

theorem liftV_axis (a : K) : liftV i c E a = X i c (-a) := by
  rw [transported i c (g := 1) (by rw [map_one,act_one]),one_mul,inv_one,mul_one]

theorem liftV_proj (v : V) (a : K) : proj (liftV i c v a) = transv v a := by
  by_cases nv : v = 0
  · rw [nv,liftV_zero,map_one]
    apply act_ext
    intro z
    rw [act_one,transv_act,smul_zero,add_zero]
  obtain ⟨g,h⟩ := move_vector (axis_ne i) nv
  rw [transported i c (g := section₀ c g) h,map_mul,map_mul,map_inv,projects,proj_x,
    axis_x,neg_neg,transv_conj,h]

theorem liftV_conj (g : M) (v : V) (a : K) :
    g * liftV i c v a * g⁻¹ = liftV i c (act (proj g) v) a := by
  by_cases nv : v = 0
  · have e : act (proj g) 0 = 0 := mulVec_zero _
    rw [nv,e,liftV_zero,mul_one,mul_inv_cancel]
  obtain ⟨l,h⟩ := move_vector (axis_ne i) nv
  rw [transported i c (g := section₀ c l) h,
    transported i c (g := g * section₀ c l) (by rw [map_mul,act_mul,projects,h]),conj_product]

theorem liftV_dual (a : K) : liftV i c F a = Y i c a := by
  have e : act (proj (W i c (-1))) E = F := by
    rw [proj_w,w_axis,show (-1:Kˣ).inv = (-1:K) by rfl,neg_neg,one_smul]
  rw [transported i c e,weyl_x,show (-1:Kˣ).inv = (-1:K) by rfl]
  simp

theorem liftV_add (v : V) (a b : K) :
    liftV i c v (a+b) = liftV i c v a * liftV i c v b := by
  by_cases nv : v = 0
  · rw [nv,liftV_zero,liftV_zero,liftV_zero,one_mul]
  obtain ⟨g,h⟩ := move_vector (axis_ne i) nv
  have e := transported i c (g := section₀ c g) h
  rw [e,e,e,neg_add,x_add,conj_mul]

theorem liftV_trivial (v : V) : liftV i c v 0 = 1 :=
  mul_left_cancel (a := liftV i c v 0) (by rw [← liftV_add,add_zero,mul_one])

theorem liftV_neg (v : V) (a : K) : liftV i c v (-a) = (liftV i c v a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← liftV_add,neg_add_cancel,liftV_trivial]

theorem liftV_smul (v : V) (r a : K) : liftV i c (r • v) a = liftV i c v (r^2*a) := by
  by_cases nv : v = 0
  · rw [nv,smul_zero,liftV_zero,liftV_zero]
  by_cases nr : r = 0
  · rw [nr,zero_smul,liftV_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,liftV_trivial]
  obtain ⟨g,h⟩ := move_vector (axis_ne i) nv
  let b := Units.mk0 r nr
  have e : act (proj (section₀ c g * T i c b)) E = r • v := by
    rw [map_mul,projects,proj_t,act_mul,h_axis,act_smul,h]
    rfl
  rw [transported i c e,transported i c (g := section₀ c g) h,conj_product,torus_x,mul_neg]
  rfl

theorem liftV_commute {v w : V} (e : form v w = 0) (a b : K) :
    Commute (liftV i c v a) (liftV i c w b) := by
  apply mul_inv_eq_iff_eq_mul.mp
  rw [liftV_conj,liftV_proj,transv_fix _ e]

end RankOne

end
end ACSP.Sp

