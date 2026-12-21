import ACSP.MetaplecticRestriction

/-! # A nonzero restriction detects the kernel away from a place in order two -/
namespace ACSP.Kernel
open ACSP.Detection Topology
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]

variable [TopologicalSpace G] [TopologicalSpace L] [IsTopologicalGroup G]
    (ρ : R →* G) (v : Factor L G) [v.incl.range.Normal]

/-- Inflation is injective by the complementary section. Every inflated
class vanishes on the omitted factor. -/
theorem away_inflation (inc : Continuous v.incl) (pr : Continuous v.proj) :
    ∃ i : MeasurableMeta ((QuotientGroup.mk' v.incl.range).comp ρ) →+ MeasurableMeta ρ,
      Function.Injective i ∧ ∀ x, toLocal ρ v inc (i x) = 0 := by
  let Q := G ⧸ v.incl.range
  let q : G →* Q := QuotientGroup.mk' v.incl.range
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  have mq : Measurable q := (show Continuous q from QuotientGroup.continuous_mk).measurable
  obtain ⟨s,cs,hs⟩ := factor_section v inc pr
  have zero (x : L) : q (v.incl x) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  have idq (y : Q) : q (s y) = y := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective v.incl.range y
    rw [hs]
    change q (x * (v.incl (v.proj x))⁻¹) = q x
    rw [map_mul,map_inv,zero,inv_one,mul_one]
  let pull : borelCocycles (q.comp ρ) →+ borelCocycles ρ :=
    { toFun b := ⟨fun z => b.val (q z.1,q z.2),
        b.property.1.comp ((mq.comp measurable_fst).prodMk (mq.comp measurable_snd)),
        fun x => by dsimp only; rw [map_one,b.property.2.1],
        fun x => by dsimp only; rw [map_one,b.property.2.2.1],
        fun x y z => by dsimp only; rw [map_mul,map_mul]; exact b.property.2.2.2.1 _ _ _,
        b.property.2.2.2.2⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  let i := QuotientAddGroup.map (borelBoundaries (q.comp ρ)) (borelBoundaries ρ) pull (by
    rintro b ⟨u,mu,eq⟩
    refine ⟨u ∘ q,mu.comp mq,fun x y => ?_⟩
    change b.val (q x,q y) = u (q x) + u (q y) - u (q (x*y))
    rw [map_mul,eq])
  refine ⟨i,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (q.comp ρ)) z
    change (↑(pull b) : BorelKernel ρ) = 0 → (↑b : BorelKernel (q.comp ρ)) = 0
    rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff]
    rintro ⟨u,mu,eq⟩
    refine ⟨u ∘ s,mu.comp cs.measurable,fun x y => ?_⟩
    have h (a b' : G) : b.val (q a,q b') = u a + u b' - u (a*b') := eq a b'
    simpa only [Function.comp_apply,idq,map_mul] using h (s x) (s y)
  intro z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (q.comp ρ)) z
  change (↑(restrictBorel ρ v.incl inc.measurable (pull b)) : BorelKernel (1 : Unit →* L)) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨0,measurable_const,fun x y => ?_⟩
  change b.val (q (v.incl x),q (v.incl y)) = 0+0-0
  rw [zero,b.property.2.1,zero_add,sub_zero]

theorem away_trivial (inc : Continuous v.incl) (pr : Continuous v.proj)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (x : MeasurableMeta ρ) (ne : toLocal ρ v inc x ≠ 0) :
    Subsingleton (MeasurableMeta ((QuotientGroup.mk' v.incl.range).comp ρ)) := by
  obtain ⟨i,inj,h⟩ := away_inflation ρ v inc pr
  have nx : x ≠ 0 := by rintro rfl; exact ne (map_zero _)
  have all (y) : i y = 0 := by
    by_contra ny
    have eq := ((Nat.card_eq_two_iff' 0).mp size).unique nx ny
    exact ne (eq.symm ▸ h y)
  exact ⟨fun a b => inj ((all a).trans (all b).symm)⟩

end
end ACSP.Kernel

