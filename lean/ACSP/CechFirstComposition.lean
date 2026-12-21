import ACSP.CechSuccessiveImages

/-! # Functoriality of pullback on first cohomology -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable {X Y : Scheme.{0}} {k : Type} [Field k]
    {o : X} {w : Y} {s : X ⟶ X} {v : Y ⟶ Y}
    {p : X ⟶ Spec (CommRingCat.of k)} (D : Atlas X s o) (E : Atlas Y v w)
    {f : Y ⟶ X} {L : X.Modules} {N : Y.Modules}
    {Z : Scheme.{0}} {g : Z ⟶ Y} {h : Z ⟶ X} {M : Z.Modules}
    {q : Y ⟶ Spec (CommRingCat.of k)} {r : Z ⟶ Spec (CommRingCat.of k)}
    [CharP k 2]

attribute [local instance] resolution_flasque image_flasque

set_option maxHeartbeats 800000

theorem pullFirstOver_class (hf : f ≫ p = q) (vanN : affineAcyclic N)
    (a : L ⟶ (Scheme.Modules.pushforward f).obj N) (x : firstCohomology p D L) :
    firstIdentification q E N vanN (pullFirstOver hf D E vanN a x) =
      changeStructureMap hf (resolutionOne N)
        (pushedClass p D f (resolutionOne N) (firstMap p D a x)) := by
  subst q
  exact (firstIdentification (f ≫ p) E N vanN).apply_symm_apply _

theorem pullFirstOver_identity (vanL : affineAcyclic L)
    {P : X.Modules} (a : P ⟶ (Scheme.Modules.pushforward (𝟙 X)).obj L)
    (x : firstCohomology p D P) :
    pullFirstOver (Category.id_comp p) D D vanL a x =
      firstMap p D (a ≫ (Scheme.Modules.pushforwardId X).hom.app L) x := by
  apply (firstIdentification p D L vanL).injective
  rw [pullFirstOver_class,← firstMap_comp]
  exact identity_class p D (U := resolutionOne L) (firstMap p D a x)

variable {z : Z} {m : Z ⟶ Z} (F : Atlas Z m z)

theorem pullFirstOver_comp (hf : f ≫ p = q) (hg : g ≫ q = r) (hh : h ≫ p = r)
    (e : g ≫ f = h) (vanN : affineAcyclic N) (vanM : affineAcyclic M)
    (a : L ⟶ (Scheme.Modules.pushforward f).obj N)
    (b : N ⟶ (Scheme.Modules.pushforward g).obj M)
    (x : firstCohomology p D L) :
    pullFirstOver hg E F vanM b (pullFirstOver hf D E vanN a x) =
      pullFirstOver hh D F vanM
        (a ≫ (Scheme.Modules.pushforward f).map b ≫ (combineImages f e).hom.app M) x := by
  subst q
  let R := resolutionOne N
  let T := (resolutionOne M).map (Scheme.Modules.pushforward g)
  have : Mono R.f := (resolutionOne_exact N).mono_f
  let y := pullFirstOver (show f ≫ p = f ≫ p from rfl) D E vanN a x
  have hy : sectionComparison (f ≫ p) E R y = pushedClass p D f R (firstMap p D a x) :=
    pullFirstOver_class D E rfl vanN a x
  have hb := pushedClass_graph p D E f (R := R) (T := T) (resolutionOne_exact N).exact
    vanN b (firstMap p D a x) y hy
  apply (firstIdentification r F M vanM).injective
  rw [pullFirstOver_class,pullFirstOver_class,← firstMap_comp,← firstMap_comp]
  refine Eq.trans ?_ (combined_class p D f (A := resolutionOne M) e hg hh
    (firstMap p D ((Scheme.Modules.pushforward f).map b) (firstMap p D a x)))
  exact congrArg (fun w => changeStructureMap hg (resolutionOne M)
    (pushQuotient (f ≫ p) g (resolutionOne M) w)) hb

end
end ACSP.Inversion.ProjectivePair.Cech

