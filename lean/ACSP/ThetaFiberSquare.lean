import ACSP.ThetaFiberDetect

/-! # The two orders of translation on the fiber of a line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k K : Type} [Field k] [CommGroup K]
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    {L : X.Modules} {D : Motions p K}

namespace Motions.Pair
set_option maxHeartbeats 800000

theorem move_comm (g h : Pair D L) : g.t ≫ h.t = h.t ≫ g.t := by
  rw [g.eq,h.eq,← D.mul,← D.mul,mul_comm]

/-- The product g*h acts first by the lift of h on sections. We compare
both composites over the same translation, then pull them back to z. -/
def fiberSquare (z : Spec (CommRingCat.of k) ⟶ X) (g h : Pair D L) (a : kˣ) : Prop :=
  (pullback z).map (overComp (move_comm g h) h.lift g.lift) =
    scalarMap (𝟙 _) ((pullback z).obj L) a.val ≫
      (pullback z).map (overComp rfl g.lift h.lift)

variable [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne L)

include rat free in
theorem product_of_fiber {g h : Pair D L} {a : kˣ} (test : fiberSquare z g h a) :
    g*h = scalarsIn a * (h*g) := by
  rw [show scalarsIn a * (h*g) = scaled (h*g) a from scale_left _ _]
  have iso : IsIso (overComp rfl g.lift h.lift) := (h*g).invertible
  apply product_eq g h _ (mul_comm g.x h.x) (move_comm g h)
  exact PointImage.compare_at_point rat free _ (overComp rfl g.lift h.lift) a.val test

include rat free in
theorem all_lifts_of_fiber {g h : Pair D L} {a : kˣ} (test : fiberSquare z g h a)
    (u v : Pair D L) (hu : u.x = g.x) (hv : v.x = h.x) :
    u*v = scalarsIn a * (v*u) := by
  let E := D.extension rat free
  have rel : g*v = E.scalar a * (v*g) :=
    E.scalar_change (product_of_fiber rat free test) hv
  obtain ⟨b,rfl⟩ := E.scalar_difference (show E.q u = E.q g from hu)
  change E.scalar b * g * v = E.scalar a * (v * (E.scalar b * g))
  rw [mul_assoc,rel,← mul_assoc,(E.central b _).eq,mul_assoc,
    ← mul_assoc (E.scalar b) v,(E.central b v).eq,mul_assoc]

end Motions.Pair
end
end ACSP.Inversion.ProjectivePair.Cech
