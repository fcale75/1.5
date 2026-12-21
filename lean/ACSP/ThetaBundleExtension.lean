import ACSP.ThetaBundleKernel

/-! # The theta extension and its tautological action -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k K : Type} [Field k] [Group K]
    {p : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules}

set_option maxHeartbeats 800000

namespace Motions
variable (D : Motions p K)
variable {z : Spec (CommRingCat.of k) ⟶ X}
    (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne L)

variable [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]

def extension : ThetaExtension k (Pair D L) K where
  scalar := Pair.scalarsIn
  inj := Pair.scalars_injective rat free
  central := Pair.central
  q := Pair.projection
  exactness := Pair.kernel rat free

def action : ThetaLinearization p L (D.extension rat free) where
  translate g := g.t
  iso := Pair.iso
  over := Pair.over
  lift g := g.lift
  invertible := Pair.invertible
  comp _ _ := rfl
  multiply g h := by
    have eq : (combineImages h.t (rfl : g.t ≫ h.t = g.t ≫ h.t)).hom.app L =
        (pushforwardComp g.t h.t).hom.app L := by
      apply Scheme.Modules.hom_ext
      intro U
      rw [combine_app]
      change L.presheaf.map (𝟙 _) = 𝟙 _
      rw [L.presheaf.map_id]
    change overComp rfl h.lift g.lift = composeTheta h.lift g.lift
    rw [overComp,eq]
    rfl
  fixed _ := rfl
  central _ := rfl

def preserves (L : X.Modules) : Prop :=
  ∀ x, Nonempty ((pullback (D.move x)).obj L ≅ L)

include rat free in
theorem surjective (h : D.preserves L) : Function.Surjective (D.extension rat free).q := by
  intro x
  obtain ⟨i⟩ := h x
  have := D.iso x
  exact ⟨⟨x,D.move x,rfl,alongSection i,LiftSquare.along_isIso i⟩,rfl⟩

end Motions

end
end ACSP.Inversion.ProjectivePair.Cech
