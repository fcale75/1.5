import ACSP.HeisenbergProduct

/-! # Separating a radical line from the other transvection directions -/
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

theorem split_direction {r b : V} (h : form r b = 0) (s a : K) :
    L (s • r + b) a = L r (a*s^2) * N r ((a*s) • b) * L b a := by
  let U := pairSpace r b
  have u := pair_left r b
  have v := pair_right r b
  have p := dir_mem i c (U.add_mem (U.smul_mem s u) v) a
  have m := mixed_mem i c u (U.smul_mem (a*s) v)
  have q := (directions i c U).mul_mem ((directions i c U).mul_mem
    (dir_mem i c u (a*s^2)) m) (dir_mem i c v a)
  apply isotropic_eq i c h p q
  apply act_ext
  intro x
  have l : form r ((a*s) • b) = 0 := by rw [form_smul_r,h,mul_zero]
  rw [map_mul,map_mul,liftV_proj,liftV_proj,liftV_proj,act_mul,act_mul,transv_act,
    transv_act r,mixed_act i c l,transv_act b]
  simp only [form_add,form_add_r,form_smul,form_smul_r,h,alt,mul_zero,add_zero]
  simp only [smul_add,smul_smul]
  module

theorem radical_product {r b d w : V} (nw : form w r ≠ 0)
    (h : form r b = 0) (k : form r d = 0) (wb : form w b = 0) (wd : form w d = 0)
    (s t : K) : L r s * N r b * (L r t * N r d) =
      L r (s+t+form b d) * N r (b+d) := by
  rw [mul_assoc,← mul_assoc (N r b),(liftV_fixed i c (mixed_fix i c h) t).eq,
    mul_assoc (L r t),mixed_product i c h k nw wb wd,liftV_add,liftV_add]
  simp only [mul_assoc]

theorem radical_form {r w : V} {U A : B} (nw : form w r ≠ 0)
    (ru : ∀ b ∈ U, form r b = 0) (wu : ∀ b ∈ U, form w b = 0)
    (cover : ∀ v ∈ A, ∃ (s : K) (b : V), b ∈ U ∧ v = s • r + b)
    {g : M} (hg : g ∈ directions i c A) :
    ∃ (t : K) (b : V) (l : M), b ∈ U ∧ l ∈ directions i c U ∧
      g = L r t * N r b * l := by
  refine dir_induction i c hg (P := fun y =>
    ∃ (t : K) (b : V) (l : M), b ∈ U ∧ l ∈ directions i c U ∧ y = L r t * N r b * l) ?_ ?_
  · exact ⟨0,0,1,U.zero_mem,(directions i c U).one_mem,by
      rw [liftV_trivial,mixed_zero,one_mul,mul_one]⟩
  rintro v hv a y _ ⟨t,d,l,hd,hl,rfl⟩
  obtain ⟨s,b,hb,rfl⟩ := cover v hv
  let m := L b a
  let x := (a*s) • b
  let z := act (proj m) d
  have hm : m ∈ directions i c U := dir_mem i c hb a
  have hx := U.smul_mem (a*s) hb
  have hz : z ∈ U := dir_preserves i c hm hd
  have f : act (proj m) r = r :=
    dir_fix i c hm (fun u hu => by rw [skew,ru u hu,neg_zero])
  have e : m * (L r t * N r d) = L r t * N r z * m := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← conj_mul,liftV_conj,mixed_conj,f]
  refine ⟨a*s^2+t+form x z,x+z,m*l,U.add_mem hx hz,(directions i c U).mul_mem hm hl,?_⟩
  rw [split_direction i c (ru b hb),← radical_product i c nw (ru x hx) (ru z hz)
    (wu x hx) (wu z hz)]
  change L r (a*s^2) * N r x * m * (L r t * N r d * l) = _
  rw [mul_assoc _ m,← mul_assoc m,e]
  simp only [mul_assoc]

end RankOne

end
end ACSP.Sp

