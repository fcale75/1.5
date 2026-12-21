import ACSP.MetaplecticRestriction
import ACSP.IsometryCSP

/-! # Divisibility by the order of the cohomology of one local factor -/
namespace ACSP.Kernel
open ACSP.Detection Topology
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]

variable [TopologicalSpace G] [TopologicalSpace L]

theorem local_dvd (e : L ≃ₜ* G) : Nat.card (LocalH2 G) ∣ Nat.card (LocalH2 L) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let f := restrictClass (1 : Unit →* G) e.toMonoidHom e.continuous.measurable
  apply AddSubgroup.card_dvd_of_injective f
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* G)) z
  change (↑(restrictBorel _ e.toMonoidHom e.continuous.measurable b) :
    BorelKernel (1 : Unit →* L)) = 0 → (↑b : BorelKernel (1 : Unit →* G)) = 0
  rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff]
  rintro ⟨u,mu,hu⟩
  refine ⟨u ∘ e.symm,mu.comp e.symm.continuous.measurable,fun x y => ?_⟩
  have a (s t : L) : b.val (e s,e t) = u s + u t - u (s*t) := hu s t
  simpa only [Function.comp_apply,e.apply_symm_apply,map_mul] using a (e.symm x) (e.symm y)

open Arithmetic
variable {ι : Type} {N : LocalGroups ι} {ρ : R →* N.H} {v : ι}

theorem higher_dvd_local [Group.IsPerfect L] (e : L ≃ₜ* N.G v) (h : HigherRankAt ρ v) :
    Nat.card (MeasurableMeta ρ) ∣ Nat.card (LocalH2 L) := by
  have : Group.IsPerfect (N.G v) :=
    Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  have := (N.factor v).normal
  obtain ⟨U,_,a⟩ := h
  exact (AddSubgroup.card_dvd_of_injective (toLocal ρ (N.factor v) (N.inclusion v))
    (toLocal_injective ρ (N.factor v) (N.inclusion v) (N.projection v) a.trivial)).trans
      (local_dvd e)

end
end ACSP.Kernel

