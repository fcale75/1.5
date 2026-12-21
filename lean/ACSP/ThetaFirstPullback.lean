import ACSP.ThetaTranslationSquare

/-! # Pullback in degree one commutes with compatible lifts

For f : Y → X and L → f_*N, compose the map on the base cover with
the injection from the direct image. Neither the cover nor any open
of the cover is required to be preserved by the translations.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X Y : Scheme.{0}} {t : X ⟶ X} {u : Y ⟶ Y} {f : Y ⟶ X}
    (square : u ≫ f = f ≫ t) {N : Y.Modules} {R : ShortComplex Y.Modules}

set_option maxHeartbeats 800000

variable {k : Type} [Field k] [CharP k 2] {p : X ⟶ Spec (CommRingCat.of k)}
    {o : X} {w : Y} {s : X ⟶ X} {v : Y ⟶ Y} (D : Atlas X s o) (E : Atlas Y v w)
    {L : X.Modules} (vanL : affineAcyclic L) (vanN : affineAcyclic N)
    (a : L ⟶ (Scheme.Modules.pushforward f).obj N)

def pullFirst (p : X ⟶ Spec (CommRingCat.of k))
    (D : Atlas X s o) (E : Atlas Y v w) (vanN : affineAcyclic N)
    (a : L ⟶ (Scheme.Modules.pushforward f).obj N) :
    firstCohomology p D L →ₗ[k] firstCohomology (f ≫ p) E N :=
  (firstEdge p D E f N vanN).val.comp (firstMap p D a)

theorem pullFirst_equivariant [IsIso t] [IsIso u]
    (α : L ⟶ (Scheme.Modules.pushforward t).obj L)
    (β : N ⟶ (Scheme.Modules.pushforward u).obj N)
    (ht : t ≫ p = p) (hu : u ≫ f ≫ p = f ≫ p)
    (comm : α ≫ (Scheme.Modules.pushforward t).map a = a ≫ pushLift square β)
    (x : firstCohomology p D L) :
    pullFirst p D E vanN a (thetaOnFirst p D vanL α ht x) =
      thetaOnFirst (f ≫ p) E vanN β hu (pullFirst p D E vanN a x) := by
  let A := resolutionOne L
  let B := resolutionOne N
  let T := B.map (Scheme.Modules.pushforward f)
  have : Mono A.f := (resolutionOne_exact L).mono_f
  have : TopCat.Presheaf.IsFlasque A.X₂.presheaf :=
    injective_module_flasque (Injective.under L)
  have : TopCat.Presheaf.IsFlasque B.X₂.presheaf :=
    injective_module_flasque (Injective.under N)
  have : TopCat.Presheaf.IsFlasque T.X₂.presheaf :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque B.X₂.presheaf f.base
  let r := extendTheta α
  let b := extendTheta β
  let y := thetaOnFirst p D vanL α ht x
  let c := sectionComparison p D T
  let i := firstIdentification p D L vanL
  let j := firstIdentification (f ≫ p) E N vanN
  have hy : sectionComparison p D A y = translatedQuotient ht r (sectionComparison p D A x) :=
    i.apply_symm_apply _
  have h := graph_naturality (R := A) (T := T) a r (pushLiftComplex square b) comm p D ht
    (resolutionOne_exact L).exact vanL x y hy
  change j.symm (pushQuotient p f B (c (firstMap p D a y))) =
    j.symm (translatedQuotient hu b
      (j (j.symm (pushQuotient p f B (c (firstMap p D a x))))))
  rw [j.apply_symm_apply]
  exact congrArg j.symm ((congrArg (pushQuotient p f B) h).trans
    (pushLift_quotient square b ht hu _))

end
end ACSP.Inversion.ProjectivePair.Cech

