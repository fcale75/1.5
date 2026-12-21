import ACSP.OddIdentityLift
import ACSP.CechChainLift

/-! # Scalar factors in a composite of bundle maps -/
namespace ACSP.Inversion.ProjectivePair.Cech.BundleChain
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {r : Z ⟶ Spec (CommRingCat.of k)}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
set_option maxHeartbeats 1000000

theorem scalar_over (hf : f ≫ p = q) (a : L ⟶ (pushforward f).obj M) (c : k) :
    scalarMap p L c ≫ a = a ≫ (pushforward f).map (scalarMap q M c) := by
  subst q
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change a.app U (scalars p U c • x) =
    scalars (f ≫ p) (f ⁻¹ᵁ U) c • (show Γ(M,f ⁻¹ᵁ U) from a.app U x)
  refine (a.app_smul (scalars p U c) x).trans ?_
  have t : X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ f.app U =
      f.appTop ≫ Y.presheaf.map (homOfLE le_top).op := f.naturality _
  let b := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have eq : (b ≫ p.appTop ≫ X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) ≫ f.app U =
      b ≫ (f ≫ p).appTop ≫ Y.presheaf.map (homOfLE le_top).op := by
    rw [Category.assoc,Category.assoc,t,Scheme.Hom.comp_appTop,Category.assoc]
  have w : f.app U (scalars p U c) = scalars (f ≫ p) (f ⁻¹ᵁ U) c :=
    congrArg (fun m : CommRingCat.of k ⟶ Γ(Y,f ⁻¹ᵁ U) => m.hom c) eq
  rw [← w]
  rfl

theorem pre_chain {K : X.Modules} (e : g ≫ f = h) (u : K ⟶ L)
    (a : L ⟶ (pushforward f).obj M) (b : M ⟶ (pushforward g).obj N) :
    chain e (u ≫ a) b = u ≫ chain e a b := by rw [chain,chain,Category.assoc]

theorem mid_chain {K : Y.Modules} (e : g ≫ f = h) (u : M ⟶ K)
    (a : L ⟶ (pushforward f).obj M) (b : K ⟶ (pushforward g).obj N) :
    chain e (a ≫ (pushforward f).map u) b = chain e a (u ≫ b) := by
  rw [chain,chain,Functor.map_comp,Category.assoc,Category.assoc]

theorem post_chain {K : Z.Modules} (e : g ≫ f = h) (u : N ⟶ K)
    (a : L ⟶ (pushforward f).obj M) (b : M ⟶ (pushforward g).obj N) :
    chain e a (b ≫ (pushforward g).map u) = chain e a b ≫ (pushforward h).map u := by
  have nat : (pushforward f).map ((pushforward g).map u) ≫ (combineImages f e).hom.app K =
      (combineImages f e).hom.app N ≫ (pushforward h).map u := (combineImages f e).hom.naturality u
  rw [chain,chain,Functor.map_comp,Category.assoc,Category.assoc,Category.assoc,nat]

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain

