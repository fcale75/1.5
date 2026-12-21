import ACSP.LocalMetaplectic

/-! # Injectivity of restriction when the kernel away from a place vanishes -/
namespace ACSP.Kernel
open ACSP.Detection Topology
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]

variable [TopologicalSpace G] [TopologicalSpace L]
    (ρ : R →* G) (v : Factor L G)

def toLocal (inc : Continuous v.incl) : MeasurableMeta ρ →+ LocalH2 L := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  exact restrictClass ρ v.incl inc.measurable

variable [IsTopologicalGroup G] [Group.IsPerfect L] [v.incl.range.Normal]

/-- Splitting over a perfect factor lets the relative class descend to
the quotient. The rational splitting descends after the same adjustment. -/
theorem toLocal_injective (inc : Continuous v.incl) (pr : Continuous v.proj)
    (away : Subsingleton (MeasurableMeta ((QuotientGroup.mk' v.incl.range).comp ρ))) :
    Function.Injective (toLocal ρ v inc) := by
  let Q := G ⧸ v.incl.range
  let q : G →* Q := QuotientGroup.mk' v.incl.range
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  have cq : Continuous q := QuotientGroup.continuous_mk
  obtain ⟨s,cs,hs⟩ := factor_section v inc pr
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries ρ) z
  change (↑(restrictBorel ρ v.incl inc.measurable b) : BorelKernel (1 : Unit →* L)) = 0 →
    (↑b : BorelKernel ρ) = 0
  rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff]
  rintro ⟨u,mu,hu⟩
  let t := fun x => u (v.proj x) - b.val (v.outside x,v.incl (v.proj x))
  have co : Continuous v.outside := continuous_id.mul (inc.comp pr).inv
  have mt : Measurable t := (mu.comp pr.measurable).sub (b.property.1.comp
    (co.measurable.prodMk (inc.comp pr).measurable))
  have e (x y : G) : b.val (x,y) = b.val (s (q x),s (q y)) + (t x + t y - t (x*y)) := by
    unfold q
    rw [hs,hs]
    exact separate_factors ρ v b u hu x y
  obtain ⟨r,hr⟩ := b.property.2.2.2.2
  let a : borelCocycles (q.comp ρ) :=
    ⟨fun z => b.val (s z.1,s z.2),
      b.property.1.comp ((cs.measurable.comp measurable_fst).prodMk
        (cs.measurable.comp measurable_snd)),
      fun x => by dsimp only; rw [map_one,b.property.2.1],
      fun x => by dsimp only; rw [map_one,b.property.2.2.1],
      fun x y z => by dsimp only; rw [map_mul,map_mul]; exact b.property.2.2.2.1 _ _ _,
      fun x => r x - t (ρ x),by
        intro x y
        dsimp only [MonoidHom.comp_apply]
        have h := (hr x y).trans (e (ρ x) (ρ y))
        rw [map_mul,eq_sub_of_add_eq h.symm]
        abel⟩
  have zero : (↑a : BorelKernel (q.comp ρ)) = 0 := away.elim _ _
  rw [QuotientAddGroup.eq_zero_iff] at zero
  obtain ⟨f,mf,hf⟩ := zero
  refine ⟨fun x => f (q x) + t x,(mf.comp cq.measurable).add mt,fun x y => ?_⟩
  have d : b.val (s (q x),s (q y)) = f (q x) + f (q y) - f (q x * q y) := hf (q x) (q y)
  dsimp only
  rw [e,d,map_mul]
  abel

end
end ACSP.Kernel

