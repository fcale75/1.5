import ACSP.ThetaQuotient

/-! # Equivariance of the injection in degree one

The translated affine cover need not equal the original one. Define
the action on the whole first cohomology using the quotient of global
sections, then compare it with the direct image on the base cover. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {Y : Scheme.{0}} {L : Y.Modules} {t : Y ⟶ Y}

set_option maxHeartbeats 800000

variable {k : Type} [Field k] [CharP k 2] {u : Y} {s : Y ⟶ Y}
    (q : Y ⟶ Spec (CommRingCat.of k)) (E : Atlas Y s u)

def firstIdentification (L : Y.Modules) (van : affineAcyclic L) :
    firstCohomology q E L ≃ₗ[k] sectionQuotient q (resolutionOne L) := by
  let R := resolutionOne L
  have ex : R.ShortExact := resolutionOne_exact L
  have := ex.mono_f
  have : TopCat.Presheaf.IsFlasque R.X₂.presheaf :=
    injective_module_flasque (Injective.under L)
  have eq := compare_upstairs q E (𝟙 Y) R ex van
  rw [Category.id_comp] at eq
  exact LinearEquiv.ofBijective (sectionComparison q E R) eq

def thetaOnFirst [IsIso t] (van : affineAcyclic L)
    (α : L ⟶ (Scheme.Modules.pushforward t).obj L) (over : t ≫ q = q) :
    firstCohomology q E L →ₗ[k] firstCohomology q E L :=
  let e := firstIdentification q E L van
  e.symm.toLinearMap.comp ((translatedQuotient over (extendTheta α)).comp e.toLinearMap)

variable {X : Scheme.{0}} {o : X} {v : X ⟶ X}
    (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X v o) {π : Y ⟶ X}

theorem firstEdge_equivariant [IsIso t] (van : affineAcyclic L)
    (α : L ⟶ (Scheme.Modules.pushforward t).obj L) (over : t ≫ π = π)
    (x : firstCohomology p D ((Scheme.Modules.pushforward π).obj L)) :
    thetaOnFirst (π ≫ p) E van α (by rw [← Category.assoc,over])
      ((firstEdge p D E π L van).val x) =
    (firstEdge p D E π L van).val (firstMap p D (liftOnImage α over) x) := by
  let R := resolutionOne L
  let A := R.map (Scheme.Modules.pushforward π)
  have : TopCat.Presheaf.IsFlasque R.X₂.presheaf :=
    injective_module_flasque (Injective.under L)
  have : TopCat.Presheaf.IsFlasque A.X₂.presheaf :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque R.X₂.presheaf π.base
  let a := extendTheta α
  let e := firstIdentification (π ≫ p) E L van
  let b := sectionComparison p D A
  let h : t ≫ π ≫ p = π ≫ p := by rw [← Category.assoc,over]
  change e.symm (translatedQuotient h a
    (e (e.symm (pushQuotient p π R (b x))))) =
    e.symm (pushQuotient p π R (b (firstMap p D (liftComplex over a).τ₁ x)))
  rw [e.apply_symm_apply]
  exact congrArg e.symm ((translate_pushQuotient over p a (b x)).symm.trans
    (congrArg (pushQuotient p π R) (sectionComparison_natural p D (liftComplex over a) x).symm))

end
end ACSP.Inversion.ProjectivePair.Cech

