import ACSP.ThetaSquareAdjust
import ACSP.ThetaSquareRatio

/-! # Existence and uniqueness above matching translations -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {L P : X.Modules} {t u f d : X ⟶ X}
    {a : L ⟶ (pushforward f).obj P} {α : L ⟶ (pushforward t).obj L}
    {β : P ⟶ (pushforward u).obj P}

set_option maxHeartbeats 800000

namespace ThetaLinearization
variable {k T K V J : Type} [Field k] [Group T] [Group K] [Group V] [Group J]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {C : ThetaExtension k T K} {C' : ThetaExtension k V J}
    (A : ThetaLinearization p L C) (B : ThetaLinearization p P C')

variable {z : Spec (CommRingCat.of k) ⟶ X}
    (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne P)
    (i : (pullback f).obj L ≅ P)

include rat free in
theorem unique_match [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (g : T) (h : V) (e : B.translate h ≫ f = f ≫ A.translate g) :
    ∃! v, C'.q v = C'.q h ∧ LiftSquare f (alongSection i) (A.lift g) (B.lift v) := by
  have := A.iso g
  have := A.invertible g
  have := B.invertible h
  obtain ⟨c,hc⟩ := LiftSquare.correct rat free i (α := A.lift g) (β := B.lift h) e
  have eq : C'.q (h * C'.scalar c) = C'.q h := by
    rw [map_mul,(C'.exactness _).mpr ⟨c,rfl⟩,mul_one]
  have pair := B.adjust h c hc
  refine ⟨_,⟨eq,pair⟩,?_⟩
  intro v hv
  exact A.pair_unique B rat free i hv.2 pair (hv.1.trans eq.symm)

end ThetaLinearization

end
end ACSP.Inversion.ProjectivePair.Cech

