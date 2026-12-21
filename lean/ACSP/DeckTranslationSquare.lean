import ACSP.DeckTrivialization

/-! # Commuting a lift with a deck translation -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M N : X.Modules} {f r t x y : X ⟶ X}

namespace DeckValue
set_option maxHeartbeats 1200000

theorem square {a : kˣ} (over : f ≫ p = p) (b : x ≫ f = r) (e : y ≫ f = f)
    (w : y ≫ r = r) (c : x ≫ y = y ≫ x)
    (i : (pullback r).obj L ≅ (pullback f).obj L)
    (hi : alongSection i = scalarMap p L a.val ≫
      overComp w (alongSection i) (bundleTransition L e)) :
    let g := alongSection (transitionIso L b ≪≫ i)
    let h := bundleTransition L e
    overComp c h g = scalarMap p ((pullback f).obj L) a.val ≫ overComp rfl g h := by
  intro g h
  have z : (y ≫ x) ≫ f = r := by rw [Category.assoc,b,w]
  apply overComp_injective L z
  change overComp z (pull f L) (overComp c (bundleTransition L e) g) =
    overComp z (pull f L) (scalarMap p _ a.val ≫ overComp rfl g h)
  rw [← overComp_assoc e c b z,transition_unit,scale over,← overComp_assoc b rfl w z]
  have eq : overComp b (pull f L) g = alongSection i := lift_map L b i
  rw [eq]
  exact hi

variable {K : Type} [CommGroup K] (D : Motions p K)

theorem lifts {a : kˣ} (over : f ≫ p = p) (base : t ≫ p = p)
    (u v : K) (b : D.move u ≫ f = f ≫ t) (e : D.move v ≫ f = f)
    (test : value p f ((pullback t).obj L) L e a) :
    ∃ g h : D.Pair ((pullback f).obj L),
      g.x = u ∧ h.x = v ∧ g*h = Motions.Pair.scalarsIn a * (h*g) := by
  have w : D.move v ≫ f ≫ t = f ≫ t := by rw [← Category.assoc,e]
  obtain ⟨i,hi⟩ := compare base e rfl test w
  have := D.iso u
  have := D.iso v
  let g : D.Pair ((pullback f).obj L) :=
    ⟨u,D.move u,rfl,alongSection (transitionIso L b ≪≫ i),LiftSquare.along_isIso _⟩
  let h : D.Pair ((pullback f).obj L) :=
    ⟨v,D.move v,rfl,bundleTransition L e,LiftSquare.along_isIso _⟩
  refine ⟨g,h,rfl,rfl,?_⟩
  rw [show Motions.Pair.scalarsIn a * (h*g) = Motions.Pair.scaled (h*g) a from
    Motions.Pair.scale_left _ _]
  exact Motions.Pair.product_eq g h _ (mul_comm u v) (g.move_comm h)
    (square over b e w (g.move_comm h) i hi)

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
