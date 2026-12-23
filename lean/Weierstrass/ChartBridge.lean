import Theorems.Thm_WeierstrassProjModel_exists_zChartAway_equiv_coordinateRing
import Definitions.Def_WeierstrassCurve_PointChart
import ACSP.WeierstrassGroupScheme

/-! # The affine chart and evaluation at finite points -/
open AlgebraicGeometry CategoryTheory WeierstrassProjModel WeierstrassCurve.DrinfeldGlobal
  ACSP.Inversion.ProjectivePair.Cech
namespace ACSP.WeierstrassBridge
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra kw_pbac_awayAlgebra
set_option maxHeartbeats 3600000
variable {k : Type} [Field k] (W : WeierstrassCurve k)
local notation "V" => W.toProjective
local notation "A" => W.toAffine.CoordinateRing

open MvPolynomial in
theorem affine_chart :
    ∃ j : Spec (CommRingCat.of A) ⟶ projModelCR V, IsOpenImmersion j ∧
      j ≫ projModelStrCR V = Spec.map (CommRingCat.ofHom (affineScalars W)) ∧
      ∀ x y (h : W.toAffine.Nonsingular x y), ∃ χ : ZChartRing V →+* k,
        Spec.map (CommRingCat.ofHom (affineEvaluation W h)) ≫ j =
          Spec.map (CommRingCat.ofHom χ) ≫ zChartι V ∧
        χ (xOverZ V) = x ∧ χ (yOverZ V) = y := by
  obtain ⟨f,bij,scalar,formula⟩ := exists_zChartAway_equiv_coordinateRing V
  let e : ZChartRing V →+* A := f
  have iso : IsIso (CommRingCat.ofHom e) :=
    (RingEquiv.ofBijective e bij).toCommRingCatIso.isIso_hom
  refine ⟨Spec.map (CommRingCat.ofHom e) ≫ zChartι V,inferInstance,?_,?_⟩
  · rw [Category.assoc]
    unfold zChartι
    rw [kw_pbac_awayι_comp_projModelStrCR,← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun r : k →+* A => Spec.map (CommRingCat.ofHom r)) scalar
  · intro x y h
    refine ⟨(affineEvaluation W h).comp e,?_,?_,?_⟩
    · rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
    · have hx := formula 1 (X 0) (by simpa only [one_smul] using
        ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k (0 : Fin 3))))
      rw [aeval_X] at hx
      change e (xOverZ V) = AdjoinRoot.mk W.toAffine.polynomial (Polynomial.C Polynomial.X) at hx
      rw [RingHom.comp_apply,hx]
      refine (AdjoinRoot.evalEval_mk (p := W.toAffine.polynomial) (x := x) (y := y) h.1
        (Polynomial.C Polynomial.X)).trans ?_
      rw [
        Polynomial.evalEval_C,Polynomial.eval_X]
    · have hy := formula 1 (X 1) (by simpa only [one_smul] using
        ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k (1 : Fin 3))))
      rw [aeval_X] at hy
      change e (yOverZ V) = AdjoinRoot.mk W.toAffine.polynomial Polynomial.X at hy
      rw [RingHom.comp_apply,hy]
      exact (AdjoinRoot.evalEval_mk (p := W.toAffine.polynomial) (x := x) (y := y) h.1
        Polynomial.X).trans (Polynomial.evalEval_X x y)

end
end ACSP.WeierstrassBridge
