import ACSP.CechFirstComposition

/-! # The action of a lift is ordinary pullback -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X Y : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {o : X} {w : Y} {s : X ⟶ X} {v : Y ⟶ Y}
    {L : X.Modules} {N : Y.Modules} {f g : Y ⟶ X} {t : X ⟶ X}
    (D : Atlas X s o) (E : Atlas Y v w)
    (vanL : affineAcyclic L) (vanN : affineAcyclic N)

set_option maxHeartbeats 800000

attribute [local instance] resolution_flasque image_flasque
variable [CharP k 2]

theorem theta_pull [IsIso t] (ht : t ≫ p = p) (a : L ⟶ (pushforward t).obj L)
    (x : firstCohomology p D L) :
    thetaOnFirst p D vanL a ht x = pullFirstOver ht D D vanL a x := by
  let i := firstIdentification p D L vanL
  let R := resolutionOne L
  apply i.injective
  rw [pullFirstOver_class]
  change i (i.symm (translatedQuotient ht (extendTheta a) (i x))) = _
  rw [i.apply_symm_apply]
  exact congrArg (fun y => changeStructureMap ht R (pushQuotient p t R y))
    (sectionComparison_natural p D (extendTheta a) x).symm

theorem pull_post (e : f ≫ p = q) (a : L ⟶ (pushforward f).obj N)
    (b : N ⟶ N) (x : firstCohomology p D L) :
    pullFirstOver e D E vanN (a ≫ (pushforward f).map b) x =
      firstMap q E b (pullFirstOver e D E vanN a x) := by
  subst q
  let R := resolutionOne N
  have : Mono R.f := (resolutionOne_exact N).mono_f
  let y := pullFirstOver (show f ≫ p = f ≫ p from rfl) D E vanN a x
  have hy : sectionComparison (f ≫ p) E R y = pushedClass p D f R (firstMap p D a x) :=
    pullFirstOver_class D E rfl vanN a x
  apply (firstIdentification (f ≫ p) E N vanN).injective
  rw [pullFirstOver_class,← firstMap_comp]
  exact (pushedClass_graph p D E f (R := R) (T := R) (resolutionOne_exact N).exact
    vanN b (firstMap p D a x) y hy).symm

end
end ACSP.Inversion.ProjectivePair.Cech
