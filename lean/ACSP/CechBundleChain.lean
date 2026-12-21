import ACSP.CechSquareIso

/-! # Associativity for maps of bundles over different schemes -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules}

set_option maxHeartbeats 800000

namespace BundleChain
variable {W : Scheme.{0}} {j : W ⟶ Z} {r : W ⟶ Y} {s : W ⟶ X} {P : W.Modules}

def chain (e : g ≫ f = h) (a : L ⟶ (pushforward f).obj M)
    (b : M ⟶ (pushforward g).obj N) : L ⟶ (pushforward h).obj N :=
  a ≫ (pushforward f).map b ≫ (combineImages f e).hom.app N

theorem combine_assoc (e : g ≫ f = h) (d : j ≫ g = r)
    (a : j ≫ h = s) (b : r ≫ f = s) (P : W.Modules) :
    (combineImages f e).hom.app ((pushforward j).obj P) ≫
        (combineImages h a).hom.app P =
      (pushforward f).map ((combineImages g d).hom.app P) ≫
        (combineImages f b).hom.app P := by
  subst h r s
  apply Scheme.Modules.hom_ext
  intro U
  rfl

theorem chain_assoc (e : g ≫ f = h) (d : j ≫ g = r)
    (u : j ≫ h = s) (v : r ≫ f = s) (a : L ⟶ (pushforward f).obj M)
    (b : M ⟶ (pushforward g).obj N) (c : N ⟶ (pushforward j).obj P) :
    chain u (chain e a b) c = chain v a (chain d b c) := by
  have natural : (combineImages f e).hom.app N ≫ (pushforward h).map c =
      (pushforward f).map ((pushforward g).map c) ≫
        (combineImages f e).hom.app ((pushforward j).obj P) :=
    ((combineImages f e).hom.naturality c).symm
  unfold chain
  simp only [Functor.map_comp,Category.assoc]
  rw [← Category.assoc ((combineImages f e).hom.app N),natural,Category.assoc,
    combine_assoc e d u v]

theorem chain_injective (L : X.Modules) (e : g ≫ f = h) (N : Z.Modules) :
    Function.Injective (fun a : (pullback f).obj L ⟶ (pushforward g).obj N =>
      chain e (pull f L) a) := by
  intro a b eq
  apply ((pullbackPushforwardAdjunction f).homEquiv L _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  apply (cancel_mono ((combineImages f e).hom.app N)).mp
  rw [Category.assoc,Category.assoc]
  exact eq

end BundleChain

end
end ACSP.Inversion.ProjectivePair.Cech
