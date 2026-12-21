import ACSP.RadicalDecomposition

/-! # Removing a radical line preserves faithfulness -/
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

local notation "N" => mixed i c

def Faithful (U : B) : Prop := ∀ g ∈ directions i c U, proj g = 1 → g = 1

variable {r w : Vec I K} {U A : Submodule K (Vec I K)} (nw : form w r ≠ 0)
    (ru : ∀ b ∈ U, form r b = 0) (wu : ∀ b ∈ U, form w b = 0)

include nw ru wu
theorem radical_faithful
    (cover : ∀ v ∈ A, ∃ (s : K) (b : V), b ∈ U ∧ v = s • r + b)
    (small : Faithful i c U) : Faithful i c A := by
  intro g hg one
  obtain ⟨t,b,l,hb,hl,rfl⟩ := radical_form i c nw ru wu cover hg
  have fix : act (proj l) w = w :=
    dir_fix i c hl (fun x hx => by rw [skew,wu x hx,neg_zero])
  have h := congrArg (fun q => act q w) one
  change act (proj (L r t * N r b * l)) w = act 1 w at h
  rw [map_mul,map_mul,act_mul,act_mul,fix,act_one,liftV_proj,transv_act,
    mixed_act i c (ru b hb),skew b w,wu b hb,neg_zero,zero_smul,add_zero,
    form_add_r,form_smul_r,ru b hb,mul_zero,add_zero] at h
  have nr : form r w ≠ 0 := by rw [skew]; exact neg_ne_zero.mpr nw
  have e := congrArg (form w) h
  rw [form_add_r,form_add_r,alt,form_smul_r,wu b hb,mul_zero,zero_add,zero_add,
    form_smul_r] at e
  have z := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right nw)).resolve_right nr
  rw [z,zero_mul,zero_smul,add_zero,add_eq_left] at h
  have bz := (smul_eq_zero.mp h).resolve_left nr
  rw [z,bz,liftV_trivial,mixed_zero,one_mul,one_mul] at one ⊢
  exact small l hl one

theorem radical_fixed {v b : V} (hv : v ∈ U) (hb : b ∈ U) (t : K)
    {l : M} (hl : l ∈ directions i c U)
    (fix : act (proj (L r t * N r b * l)) v = v) :
    act (proj l) v = v ∧ form b v = 0 := by
  have z := dir_preserves i c hl hv
  rw [map_mul,map_mul,act_mul,act_mul,liftV_proj,transv_act,mixed_act i c (ru b hb),
    ru _ z,zero_smul,add_zero,form_add_r,form_smul_r,alt,mul_zero,add_zero,
    ru _ z,mul_zero,zero_smul,add_zero] at fix
  have e := congrArg (form w) fix
  rw [form_add_r,wu _ z,wu _ hv,zero_add,form_smul_r] at e
  have f := (mul_eq_zero.mp e).resolve_right nw
  rw [f,zero_smul,add_zero] at fix
  exact ⟨fix,fix ▸ f⟩

end RankOne

end
end ACSP.Sp

