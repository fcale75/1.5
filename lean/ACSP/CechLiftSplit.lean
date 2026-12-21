import ACSP.CechChainLift

/-! # A section splitting restriction still splits it after multiplication -/
namespace ACSP.Inversion.ProjectivePair.Cech.BundleChain
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X Y : Scheme.{0}} {p : X ⟶ Y} {d : Y ⟶ X}
    {f : X ⟶ X} {g : Y ⟶ Y} {L : X.Modules} {M : Y.Modules}
set_option maxHeartbeats 900000

theorem lift_split (r : d ≫ p = 𝟙 Y) (a : M ⟶ (pushforward p).obj L)
    (i : (pullback d).obj L ≅ M)
    (split : chain r a (alongSection i) = (pushforwardId Y).inv.app M)
    (e : p ≫ g = f ≫ p) (sq : d ≫ f = g ≫ d) :
    chain r (lift e (chain rfl a (pull f L))) (alongSection (squareIso sq i)) =
      (pushforwardId Y).inv.app ((pullback g).obj M) := by
  have z : (g ≫ d) ≫ p = g := by rw [Category.assoc,r,Category.comp_id]
  have t : d ≫ f ≫ p = g := by rw [← Category.assoc,sq,z]
  apply chain_injective M (Category.id_comp g)
  change chain (Category.id_comp g) (pull g M) (chain r _ _) =
    chain (Category.id_comp g) (pull g M) _
  rw [← chain_assoc e r t (Category.id_comp g),chain_lift,
    chain_assoc rfl sq t z,unit_square,← chain_assoc r rfl (Category.comp_id g) z,
    split,chain_left_id,chain_right_id]

theorem subsingleton_of_split (r : d ≫ p = 𝟙 Y)
    (a : M ⟶ (pushforward p).obj L) (b : L ⟶ (pushforward d).obj M)
    (split : chain r a b = (pushforwardId Y).inv.app M)
    (zero : Subsingleton Γ(L,⊤)) : Subsingleton Γ(M,⊤) := by
  constructor
  intro x y
  have eq := zero.elim (a.app ⊤ x) (a.app ⊤ y)
  have h : (chain r a b).app ⊤ x = (chain r a b).app ⊤ y :=
    congrArg (fun t => ((combineImages p r).hom.app M).app ⊤ (b.app ⊤ t)) eq
  rw [split] at h
  exact h

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain
