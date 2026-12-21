import ACSP.TheoremBExceptionalRank

/-! # Inverting a single place in a product of compact open subgroups -/
namespace ACSP.LocalGroups
open Arithmetic
noncomputable section
variable {ι : Type} {L : LocalGroups ι} (B : L.Box) (v : ι)

theorem Box.mem_away (g : L.H) :
    letI := (L.factor v).normal
    let H := (L.factor v).incl.range
    QuotientGroup.mk' H g ∈ awayLevel B.level H ↔
      ∀ w : ι, w ≠ v → g w ∈ B.U w := by
  let _ := (L.factor v).normal
  let H := (L.factor v).incl.range
  let q := QuotientGroup.mk' H
  constructor
  · rintro ⟨b,hb,e⟩ w ne
    obtain ⟨u,hu⟩ := QuotientGroup.eq.mp e
    have hw := L.disjoint ne u
    rw [hu,map_mul,map_inv,inv_mul_eq_one] at hw
    change (L.factor w).proj g ∈ _
    rw [← hw]
    exact hb w
  intro hg
  let t := (L.factor v).incl ((L.factor v).proj g)⁻¹
  have qt : q t = 1 := (QuotientGroup.eq_one_iff t).mpr ⟨_,rfl⟩
  refine ⟨g*t,?_,show q (g*t) = q g from by rw [map_mul,qt,mul_one]⟩
  intro w
  change (L.factor w).proj (g*t) ∈ B.U w
  rw [map_mul]
  by_cases ne : w = v
  · subst w
    rw [show (L.factor v).proj t = ((L.factor v).proj g)⁻¹ from (L.factor v).left _,
      mul_inv_cancel]
    exact (B.U v).one_mem
  rw [show (L.factor w).proj t = 1 from L.disjoint ne _,mul_one]
  exact hg w ne

end
end ACSP.LocalGroups
