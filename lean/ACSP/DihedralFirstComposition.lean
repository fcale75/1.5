import ACSP.DihedralFirstLinear

/-! # Composition on first cohomology of modules -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Scheme.Modules
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] extFirst
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {r : Z ⟶ Spec (CommRingCat.of k)}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}

theorem linear_chain (hf : f ≫ p = q) (hg : g ≫ q = r) (hh : h ≫ p = r)
    (e : g ≫ f = h) (a : L ⟶ (pushforward f).obj M) (b : M ⟶ (pushforward g).obj N)
    (x : sheafGroup p L 1) :
    linear hh (BundleChain.chain e a b) x = linear hg b (linear hf a x) := by
  subst h
  have eq : (combineImages f (rfl : g ≫ f = g ≫ f)).hom.app N =
      (pushforwardComp g f).hom.app N := by
    apply Scheme.Modules.hom_ext
    intro U
    change N.presheaf.map (𝟙 _) = 𝟙 _
    rw [N.presheaf.map_id]
  unfold BundleChain.chain
  rw [eq]
  exact pull_comp (forgetLift a) (forgetLift b) x

theorem linear_scalar (hf : f ≫ p = q) (a : L ⟶ (pushforward f).obj M)
    (c : k) (x : sheafGroup p L 1) :
    linear hf (a ≫ (pushforward f).map (scalarMap q M c)) x = c • linear hf a x :=
  pull_post (forgetLift a) ((additiveSheaf Y).map (scalarMap q M c)) x

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
