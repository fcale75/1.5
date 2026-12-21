import ACSP.RigidBundleScalar

/-! # Compatibility of a pair of theta lifts is independent of the bundle isomorphism -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    {L : X.Modules} {U : X.Opens} {N : (Spec (CommRingCat.of k)).Modules}

set_option maxHeartbeats 800000


variable {P : X.Modules} {t u f g : X ⟶ X}

/-- Fix the translations t and u, their lifts, and the map f. -/
def LiftSquare (f : X ⟶ X) (a : L ⟶ (pushforward f).obj P)
    (α : L ⟶ (pushforward t).obj L) (β : P ⟶ (pushforward u).obj P) : Prop :=
  ∃ e : u ≫ f = f ≫ t, α ≫ (pushforward t).map a = a ≫ pushLift e β

theorem LiftSquare.change [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne P) (over : u ≫ p = p)
    {α : L ⟶ (pushforward t).obj L} {β : P ⟶ (pushforward u).obj P}
    {i : (pullback f).obj L ≅ P} (h : LiftSquare f (alongSection i) α β)
    (eq : f = g) (b : L ⟶ (pushforward g).obj P) : LiftSquare g b α β := by
  subst g
  obtain ⟨sq,comm⟩ := h
  obtain ⟨c,hc⟩ := along_constant rat free i b
  have sc : β ≫ (pushforward u).map (scalarMap p P c) = scalarMap p P c ≫ β :=
    (scalar_equivariant p P over β c).symm
  refine ⟨sq,?_⟩
  rw [hc,Functor.map_comp,← Category.assoc,comm,Category.assoc,
    pushLift_natural sq _ sc,Category.assoc]

end
end ACSP.Inversion.ProjectivePair.Cech

