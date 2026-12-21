import ACSP.DirectionGroup

/-! # Transport of the lifted plane group to an arbitrary symplectic pair -/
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

local notation "L" => liftV i c
local notation "B" => Submodule K (Vec I K)

def pairSpace (v w : V) : B where
  carrier := {z | ∃ s t : K, z = s • v + t • w}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨s,t,rfl⟩ ⟨a,b,rfl⟩
    exact ⟨s+a,t+b,by rw [add_smul,add_smul,add_add_add_comm]⟩
  smul_mem' := by
    rintro k _ ⟨s,t,rfl⟩
    exact ⟨k*s,k*t,by rw [smul_add,smul_smul,smul_smul]⟩

omit [CharZero K] [MeasurableSpace (GroupSp I K)] [Fintype I] [DecidableEq I] in
theorem pair_left (v w : V) : v ∈ pairSpace v w := ⟨1,0,by simp⟩

omit [CharZero K] [MeasurableSpace (GroupSp I K)] [Fintype I] [DecidableEq I] in
theorem pair_right (v w : V) : w ∈ pairSpace v w := ⟨0,1,by simp⟩

theorem standard_plane (s t a : K) : L (s • E + t • F) a ∈ planeGroup i c := by
  by_cases ht : t = 0
  · rw [ht,zero_smul,add_zero,liftV_smul,liftV_axis]
    exact x_mem i c _
  have e : act (proj (X i c (s/t))) (t • F) = s • E + t • F := by
    rw [proj_x,act_smul,axis_x,transv_act,skew E F,axis_pair,neg_mul_neg,mul_one,
      smul_add,smul_smul,mul_div_cancel₀ _ ht,add_comm]
  rw [← e,← liftV_conj,liftV_smul,liftV_dual]
  exact (planeGroup i c).mul_mem ((planeGroup i c).mul_mem (x_mem i c _) (y_mem i c _))
    ((planeGroup i c).inv_mem (x_mem i c _))

theorem pair_transport {v w : V} (nz : form w v ≠ 0) :
    ∃ q : M, act (proj q) E = v ∧ ∀ g ∈ directions i c (pairSpace v w),
      q⁻¹ * g * q ∈ planeGroup i c := by
  let t := form w v
  have e : form (t⁻¹ • w) v = 1 := by rw [form_smul]; exact inv_mul_cancel₀ nz
  obtain ⟨u,hu,fu⟩ := move_pair ((axis_pair i).trans e.symm) (e.trans_ne one_ne_zero)
  let q := section₀ c u
  have move (a b : K) : act (proj q) (a • E + (b*t) • F) = a • v + b • w := by
    rw [show proj q = u from rfl,act_add,act_smul,act_smul,hu,fu,smul_smul,
      mul_inv_cancel_right₀ nz]
  refine ⟨q,hu,?_⟩
  intro g hg
  refine dir_induction i c hg (P := fun g => q⁻¹*g*q ∈ planeGroup i c) ?_ ?_
  · rw [mul_one,inv_mul_cancel]; exact (planeGroup i c).one_mem
  rintro _ ⟨a,b,rfl⟩ x y _ hy
  rw [← move a b,← liftV_conj]
  have h := (planeGroup i c).mul_mem (standard_plane i c a (b*t) x) hy
  convert h using 1
  group

variable (tor : ∀ a b, T i c a * T i c b = T i c (a*b))
include tor

theorem pair_fixed {v w : V} (nz : form w v ≠ 0) {g : M}
    (hg : g ∈ directions i c (pairSpace v w)) (fix : act (proj g) v = v) :
    ∃ a, g = L v a := by
  obtain ⟨q,hq,h⟩ := pair_transport i c nz
  have e : act (proj (q⁻¹*g*q)) E = E := by
    rw [map_mul,map_mul,map_inv,act_mul,act_mul,hq,fix,← hq,act_return]
  obtain ⟨t,ht⟩ := plane_stabilizer i c tor (h g hg) e
  refine ⟨-t,?_⟩
  rw [transported i c hq,neg_neg,← ht]
  group

theorem pair_faithful {v w : V} (nz : form w v ≠ 0) {g : M}
    (hg : g ∈ directions i c (pairSpace v w)) (one : proj g = 1) : g = 1 := by
  obtain ⟨q,_,h⟩ := pair_transport i c nz
  have e := plane_faithful i c tor (h g hg) (by rw [map_mul,map_mul,map_inv,one,mul_one,inv_mul_cancel])
  rw [mul_assoc,inv_mul_eq_one] at e
  exact mul_right_cancel (e.symm.trans (one_mul q).symm)

end RankOne

end
end ACSP.Sp

