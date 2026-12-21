import ACSP.IsotropicFaithful

/-! # The mixed term in a transvection along a sum of orthogonal vectors -/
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

def mixed (r b : V) : M := L (r+b) 1 * L r (-1) * L b (-1)
local notation "N" => mixed i c

theorem mixed_mem {U : B} {r b : V} (hr : r ∈ U) (hb : b ∈ U) :
    N r b ∈ directions i c U := by
  unfold mixed
  exact (directions i c U).mul_mem ((directions i c U).mul_mem
    (dir_mem i c (U.add_mem hr hb) _) (dir_mem i c hr _)) (dir_mem i c hb _)

theorem mixed_conj (g : M) (r b : V) :
    g * N r b * g⁻¹ = N (act (proj g) r) (act (proj g) b) := by
  rw [mixed,← conj_mul,← conj_mul,liftV_conj,liftV_conj,liftV_conj,act_add,mixed]

theorem mixed_act {r b : V} (h : form r b = 0) (x : V) :
    act (proj (N r b)) x = x + form r x • b + form b x • r := by
  have e : form b r = 0 := by rw [skew,h,neg_zero]
  simp only [mixed,map_mul,liftV_proj,act_mul,transv_act,form_add,form_add_r,form_smul_r,
    alt,h,e,mul_zero,add_zero]
  simp only [neg_one_mul,one_mul,smul_add,add_smul,neg_smul]
  abel

theorem mixed_fix {r b : V} (h : form r b = 0) : act (proj (N r b)) r = r := by
  rw [mixed_act i c h,alt,skew b r,h,neg_zero,zero_smul,zero_smul,add_zero,add_zero]

theorem mixed_zero (r : V) : N r 0 = 1 := by
  rw [mixed,add_zero,liftV_zero,mul_one,← liftV_add,add_neg_cancel,liftV_trivial]

theorem mixed_scale {r b : V} (h : form r b = 0) (a : K) :
    N (a • r) b = N r (a • b) := by
  have l := pair_left r b
  have u := pair_right r b
  have p := mixed_mem i c ((pairSpace r b).smul_mem a l) u
  have q := mixed_mem i c l ((pairSpace r b).smul_mem a u)
  apply isotropic_eq i c h p q
  apply act_ext
  intro x
  rw [mixed_act i c (show form (a • r) b = 0 by rw [form_smul,h,mul_zero]),
    mixed_act i c (show form r (a • b) = 0 by rw [form_smul_r,h,mul_zero]),
    form_smul,form_smul,smul_smul,smul_smul,mul_comm a (form r x),mul_comm a (form b x)]

theorem mixed_double {r b : V} (h : form r b = 0) : N ((2:K) • r) b = (N r b)^2 := by
  have l := pair_left r b
  have u := pair_right r b
  have p := mixed_mem i c ((pairSpace r b).smul_mem (2:K) l) u
  have q := (directions i c _).pow_mem (mixed_mem i c l u) 2
  apply isotropic_eq i c h p q
  apply act_ext
  intro x
  have e : form b r = 0 := by rw [skew,h,neg_zero]
  rw [mixed_act i c (show form ((2:K) • r) b = 0 by rw [form_smul,h,mul_zero]),pow_two,
    map_mul,act_mul]
  simp only [mixed_act i c h,form_add_r,form_smul,form_smul_r,h,e,alt,mul_zero,add_zero]
  simp only [two_mul,add_smul,two_smul,smul_add]
  abel

theorem mixed_shift {r b : V} (h : form r b = 0) (a : K) :
    N r (b + a • r) = L r (2*a) * N r b := by
  have l := pair_left r b
  have u := pair_right r b
  have p := mixed_mem i c l ((pairSpace r b).add_mem u ((pairSpace r b).smul_mem a l))
  have q := (directions i c _).mul_mem (dir_mem i c l (2*a)) (mixed_mem i c l u)
  apply isotropic_eq i c h p q
  apply act_ext
  intro x
  rw [mixed_act i c (show form r (b+a • r) = 0 by rw [form_add_r,h,form_smul_r,alt,mul_zero,add_zero]),
    map_mul,act_mul,liftV_proj,transv_act,mixed_act i c h]
  simp only [form_add,form_add_r,form_smul,form_smul_r,h,alt,mul_zero,add_zero]
  rw [smul_add,smul_smul,add_smul,mul_comm (form r x) a,two_mul,add_mul,add_smul]
  abel

end RankOne

end
end ACSP.Sp

