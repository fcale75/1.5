import ACSP.ThetaSquareScalars
import ACSP.PointImageNormalize

/-! # Pairs of a translation and a lift to a line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k K : Type} [Field k] [Group K]
    {p : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules}

set_option maxHeartbeats 800000

structure Motions (p : X ⟶ Spec (CommRingCat.of k)) (K : Type) [Group K] where
  move : K → (X ⟶ X)
  over : ∀ x, move x ≫ p = p
  one : move 1 = 𝟙 X
  mul : ∀ x y, move (x*y) = move x ≫ move y

namespace Motions
variable (D : Motions p K)

theorem iso (x : K) : IsIso (D.move x) := by
  refine ⟨D.move x⁻¹,?_,?_⟩
  · rw [← D.mul,mul_inv_cancel,D.one]
  · rw [← D.mul,inv_mul_cancel,D.one]

structure Pair (D : Motions p K) (L : X.Modules) : Type where
  x : K
  t : X ⟶ X
  eq : t = D.move x
  lift : L ⟶ (pushforward t).obj L
  invertible : IsIso lift

variable {D}
namespace Pair

theorem iso (g : Pair D L) : IsIso g.t := g.eq.symm ▸ D.iso g.x

theorem over (g : Pair D L) : g.t ≫ p = p := by rw [g.eq,D.over]

instance instOne : One (Pair D L) where
  one := ⟨1,𝟙 X,D.one.symm,(pushforwardId X).inv.app L,by infer_instance⟩

instance instMul : Mul (Pair D L) where
  mul g h := ⟨g.x*h.x,g.t ≫ h.t,by rw [g.eq,h.eq,D.mul],
    overComp rfl h.lift g.lift,by
      have := h.invertible
      have := g.invertible
      unfold overComp
      infer_instance⟩

theorem product_eq (g h r : Pair D L) (hx : g.x*h.x = r.x) (e : g.t ≫ h.t = r.t)
    (he : overComp e h.lift g.lift = r.lift) : g*h = r := by
  obtain ⟨x,t,eq,b,hb⟩ := r
  change g.x*h.x = x at hx
  change g.t ≫ h.t = t at e
  subst x t
  change overComp rfl h.lift g.lift = b at he
  subst b
  rfl

end Pair
end Motions

end
end ACSP.Inversion.ProjectivePair.Cech
