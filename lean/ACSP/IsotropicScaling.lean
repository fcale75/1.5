import ACSP.AnyPlane

/-! # Simultaneous dilations of perpendicular directions -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
local notation "V" => Vec I K
local notation "H" => GroupSp I K

theorem scale_along {v w : V} (nw : form w v ≠ 0) {a : K} (na : a ≠ 0) :
    ∃ g : H, act g v = a • v ∧ ∀ z, form v z = 0 → form w z = 0 → act g z = z := by
  have n : form (a • v) w ≠ 0 := by
    rw [form_smul,skew]
    exact mul_ne_zero na (neg_ne_zero.mpr nw)
  refine ⟨transv (a • v - w) (form (a • v) w)⁻¹ * transv (w-v) (form w v)⁻¹,
    by rw [act_mul,transv_step v w nw,transv_step w _ n],?_⟩
  intro z hv hw
  rw [act_mul,transv_fix _ (show form (w-v) z = 0 by rw [form_sub,hw,hv,sub_zero])]
  exact transv_fix _ (by rw [form_sub,form_smul,hv,hw,mul_zero,sub_zero])

theorem scale_vector (v : V) {a : K} (na : a ≠ 0) : ∃ g : H, act g v = a • v := by
  by_cases h : v = 0
  · exact ⟨1,by rw [act_one,h,smul_zero]⟩
  obtain ⟨_,hn⟩ := nonorthogonal h
  obtain ⟨g,hg,_⟩ := scale_along hn na
  exact ⟨g,hg⟩

theorem scale_pair {v w : V} (orth : form v w = 0) {a : K} (na : a ≠ 0) :
    ∃ g : H, act g v = a • v ∧ act g w = a • w := by
  by_cases nv : v = 0
  · obtain ⟨g,h⟩ := scale_vector w na
    exact ⟨g,by rw [nv,smul_zero]; exact mulVec_zero _,h⟩
  by_cases nw : w = 0
  · obtain ⟨g,h⟩ := scale_vector v na
    exact ⟨g,h,by rw [nw,smul_zero]; exact mulVec_zero _⟩
  rcases alternative_partner (z := w) nv with ⟨t,rfl⟩ | ⟨b,hb,eb⟩
  · obtain ⟨g,h⟩ := scale_vector v na
    exact ⟨g,h,by rw [act_smul,h,smul_comm]⟩
  rcases alternative_partner (z := v) nw with ⟨t,rfl⟩ | ⟨d,hd,ed⟩
  · obtain ⟨g,h⟩ := scale_vector w na
    exact ⟨g,by rw [act_smul,h,smul_comm],h⟩
  obtain ⟨g,hg,fg⟩ := scale_along hb na
  obtain ⟨l,hl,fl⟩ := scale_along hd na
  have e := fl v (by rw [skew,orth,neg_zero]) ed
  exact ⟨g*l,by rw [act_mul,e,hg],by rw [act_mul,hl,act_smul,fg w orth eb]⟩

theorem scale_span {v w : V} (orth : form v w = 0) {a : K} (na : a ≠ 0) :
    ∃ g : H, ∀ z ∈ pairSpace v w, act g z = a • z := by
  obtain ⟨g,hv,hw⟩ := scale_pair orth na
  refine ⟨g,?_⟩
  rintro _ ⟨s,t,rfl⟩
  rw [act_add,act_smul,act_smul,hv,hw,smul_add,smul_comm s a,smul_comm t a]

theorem orth_pair {v w : V} (orth : form v w = 0)
    {a b : V} (ha : a ∈ pairSpace v w) (hb : b ∈ pairSpace v w) : form a b = 0 := by
  obtain ⟨s,t,rfl⟩ := ha
  obtain ⟨x,y,rfl⟩ := hb
  have e : form w v = 0 := by rw [skew,orth,neg_zero]
  simp only [form_add,form_add_r,form_smul,form_smul_r,alt,orth,e,mul_zero,add_zero]

end RankOne

end
end ACSP.Sp

