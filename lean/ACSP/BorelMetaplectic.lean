import ACSP.MetaplecticCocycles
import ACSP.BorelRegularization
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Comparison in degree two for a metaplectic kernel of order two

Use Borel cocycles satisfying the identities everywhere, modulo
coboundaries of Borel cochains. The group on the rational side is
discrete. This comparison only uses the order on the Borel side.
-/
namespace ACSP.Kernel
open Topology
noncomputable section
variable {R G : Type} [Group R] [Group G] (ρ : R →* G)

section Measurable
variable [MeasurableSpace G]

abbrev borelCocycles := relativeCocycles ρ Measurable measurable_const Measurable.add Measurable.neg
abbrev borelBoundaries := relativeBoundaries (borelCocycles ρ) Measurable
  measurable_const Measurable.add Measurable.neg

abbrev BorelKernel := (borelCocycles ρ) ⧸ (borelBoundaries ρ)

theorem borel_twice (size : Nat.card (BorelKernel ρ) = 2) (b : borelCocycles ρ) :
    ∃ u : G → Circle, Measurable u ∧ ∀ x y,
      b.val (x,y) + b.val (x,y) = u x + u y - u (x*y) := by
  have h := killed_by_two size (QuotientAddGroup.mk' (borelBoundaries ρ) b)
  rw [← map_add] at h
  exact (QuotientAddGroup.eq_zero_iff (N := borelBoundaries ρ) (b+b)).mp h

variable [TopologicalSpace G] [BorelSpace G] [SecondCountableTopology G]

def forgetContinuity : splitCocycles ρ →+ borelCocycles ρ where
  toFun b := ⟨b.val,b.property.1.measurable,b.property.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def comparison : Meta ρ →+ BorelKernel ρ :=
  QuotientAddGroup.map (boundaries ρ) (borelBoundaries ρ) (forgetContinuity ρ) (by
    rintro b ⟨u,cu,hu⟩
    exact ⟨u,cu.measurable,hu⟩)

variable [IsTopologicalGroup G] [BaireSpace G]

theorem comparison_injective : Function.Injective (comparison ρ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries ρ) z
  change (↑(forgetContinuity ρ b) : BorelKernel ρ) = 0 → (↑b : Meta ρ) = 0
  rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff]
  rintro ⟨u,mu,hu⟩
  exact ⟨u,cochain_continuous mu b.property.1 (fun x y => (hu x y).symm),hu⟩

variable [TotallyDisconnectedSpace G] [BaireSpace (G × G)]

theorem comparison_surjective (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (size : Nat.card (BorelKernel ρ) = 2) : Function.Surjective (comparison ρ) := by
  intro z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries ρ) z
  obtain ⟨u,mu,twice⟩ := borel_twice ρ size b
  obtain ⟨m,l,r,coc,t,ht⟩ := b.property
  obtain ⟨w,mw,one,c⟩ := regularize U.toSubgroup U.isOpen cp b.val m l coc u mu twice
  have split (x y : R) : (t x - w (ρ x)) + (t y - w (ρ y)) - (t (x*y) - w (ρ (x*y))) =
      adjust b.val w (ρ x,ρ y) := by
    simp only [adjust,map_mul,← ht]
    abel
  let d : splitCocycles ρ := ⟨adjust b.val w,c,by simp [adjust,l,one],by simp [adjust,r,one],
    adjust_cocycle coc w,fun x => t x - w (ρ x),split⟩
  refine ⟨metaClass ρ d,Eq.symm ?_⟩
  change (↑b : BorelKernel ρ) = ↑(forgetContinuity ρ d)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨w,mw,fun x y => ?_⟩
  change b.val (x,y) - (b.val (x,y) - _) = _
  rw [sub_sub_cancel]

end Measurable

variable [TopologicalSpace G]

abbrev MeasurableMeta := @BorelKernel R G _ _ ρ (borel G)

theorem continuous_order [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (size : Nat.card (MeasurableMeta ρ) = 2) : Nat.card (Meta ρ) = 2 := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := cp.locallyCompactSpace_of_mem_nhds_of_group (U.isOpen.mem_nhds U.one_mem)
  exact (Nat.card_congr (Equiv.ofBijective (comparison ρ)
    ⟨comparison_injective ρ,comparison_surjective ρ U cp size⟩)).trans size

end
end ACSP.Kernel
