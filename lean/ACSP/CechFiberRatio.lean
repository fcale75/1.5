import ACSP.CechThetaPull
import ACSP.ThetaSquareRatio

/-! # Restriction after translation differs from restriction to the translated fiber by a unit -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X Y : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {o : X} {w : Y} {s : X ⟶ X} {v : Y ⟶ Y}
    {L : X.Modules} {N : Y.Modules} {f g : Y ⟶ X} {t : X ⟶ X}
    (D : Atlas X s o) (E : Atlas Y v w)
    (vanL : affineAcyclic L) (vanN : affineAcyclic N)

set_option maxHeartbeats 800000
open CategoryTheory.Limits (zero_comp comp_zero)
variable {z : Spec (CommRingCat.of k) ⟶ Y}
    (rat : z ≫ q = 𝟙 _) (free : LocalFrameMap.locallyFreeOne N)

include rat free in
theorem restriction_ne_zero (i : (pullback f).obj L ≅ N) : alongSection i ≠ 0 := by
  intro eq
  have h : scalarMap q N 0 = 𝟙 N := by
    apply (cancel_epi i.hom).mp
    apply ((pullbackPushforwardAdjunction f).homEquiv L N).injective
    rw [Adjunction.homEquiv_naturality_right,Adjunction.homEquiv_naturality_right]
    change alongSection i ≫ _ = alongSection i ≫ _
    rw [eq,zero_comp,zero_comp]
  exact zero_ne_one (LiftSquare.scalar_faithful rat free h)

variable [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]

include rat free in
theorem restriction_ratio [IsIso t] (a : L ⟶ (pushforward t).obj L) [IsIso a]
    (e : f ≫ t = g) (i : (pullback f).obj L ≅ N) (j : (pullback g).obj L ≅ N) :
    ∃ c : kˣ, a ≫ (pushforward t).map (alongSection i) ≫ (combineImages t e).hom.app N =
      alongSection j ≫ (pushforward g).map (scalarMap q N c.val) := by
  obtain ⟨c,hc⟩ := along_constant rat free j
    (a ≫ (pushforward t).map (alongSection i) ≫ (combineImages t e).hom.app N)
  have nz : c ≠ 0 := by
    intro h
    have : (pushforward t).IsEquivalence := translation_equivalence t
    rw [h,PointImage.scalar_zero,Functor.map_zero,comp_zero] at hc
    apply restriction_ne_zero rat free i
    apply (pushforward t).map_injective
    apply (cancel_mono ((combineImages t e).hom.app N)).mp
    apply (cancel_epi a).mp
    rw [hc,Functor.map_zero,zero_comp,comp_zero]
  exact ⟨Units.mk0 c nz,hc⟩

variable [CharP k 2]
include rat free in
theorem translated_pullback_first [IsIso t] (a : L ⟶ (pushforward t).obj L) [IsIso a]
    (ht : t ≫ p = p) (hf : f ≫ p = q) (hg : g ≫ p = q) (e : f ≫ t = g)
    (i : (pullback f).obj L ≅ N) (j : (pullback g).obj L ≅ N) :
    ∃ c : kˣ, ∀ x, pullFirstOver hf D E vanN (alongSection i) (thetaOnFirst p D vanL a ht x) =
      c.val • pullFirstOver hg D E vanN (alongSection j) x := by
  obtain ⟨c,hc⟩ := restriction_ratio rat free a e i j
  refine ⟨c,fun x => ?_⟩
  rw [theta_pull,pullFirstOver_comp D D E ht hf hg e vanL vanN,hc,pull_post,firstMap_scalar]

end
end ACSP.Inversion.ProjectivePair.Cech
