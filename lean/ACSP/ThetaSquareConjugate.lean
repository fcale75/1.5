import ACSP.ThetaSquareRatio

/-! # A scalar change of the lift of inversion leaves conjugation unchanged -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {L P : X.Modules} {t u f d : X ⟶ X}
    {a : L ⟶ (pushforward f).obj P} {α : L ⟶ (pushforward t).obj L}
    {β : P ⟶ (pushforward u).obj P}

set_option maxHeartbeats 800000

namespace LiftSquare

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {z : Spec (CommRingCat.of k) ⟶ X}

theorem rescale_source (r : LiftSquare f a α β) (over : t ≫ p = p) (c : k) :
    LiftSquare f (scalarMap p L c ≫ a) α β := by
  obtain ⟨e,h⟩ := r
  refine ⟨e,?_⟩
  rw [Functor.map_comp,← Category.assoc,← scalar_equivariant p L over α c,
    Category.assoc,h,Category.assoc]

variable {v w t' u' : X ⟶ X}
    {δ : L ⟶ (pushforward v).obj L} {η : P ⟶ (pushforward w).obj P}
    {α' : L ⟶ (pushforward t').obj L} {β' : P ⟶ (pushforward u').obj P}

theorem conjugate [IsIso v] [IsIso δ] (r : LiftSquare f a α β)
    (pair : LiftSquare f a δ η)
    (x : LiftSquare v δ α α') (y : LiftSquare w η β β') :
    LiftSquare f a α' β' := by
  obtain ⟨e,_⟩ := id x
  obtain ⟨d,_⟩ := id y
  apply pair.cancel e d
  rw [← (over_iff rfl e).mp x,← (over_iff rfl d).mp y]
  exact r.compose pair rfl rfl

theorem conjugate_over [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    [IsIso v] [IsIso δ] [IsIso η] (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne P)
    (i : (pullback f).obj L ≅ P) (r : LiftSquare f (alongSection i) α β)
    (e : w ≫ f = f ≫ v) (over : u ≫ p = p)
    (x : LiftSquare v δ α α') (y : LiftSquare w η β β') :
    LiftSquare f (alongSection i) α' β' := by
  obtain ⟨c,h⟩ := correct rat free i (α := δ) (β := η) e
  exact r.conjugate h x (y.rescale_source over c.val)

end LiftSquare

end
end ACSP.Inversion.ProjectivePair.Cech

