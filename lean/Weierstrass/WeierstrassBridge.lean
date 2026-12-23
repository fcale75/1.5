import ACSP.KrullDimensionLaws
import PointBridge
import CurveOpenDimension
import Theorems.Thm_WeierstrassProjModel_projModelStrCR_isProper
import Theorems.Thm_WeierstrassProjModel_kw_hgi_geometricallyIntegral_of_baseChangeIso
import Theorems.Thm_WeierstrassProjModel_kw_bc_baseChangeIso
import Theorems.Thm_WeierstrassProjModel_exists_relativeGroupLaw_one_eq_zeroSect_isPointsEval_of_isElliptic_of_isDomain
import Theorems.Thm_WeierstrassProjModel_exists_isPointsEval_apply_eq_some_of_eq_comp_zChartInclusion_of_isDomain

/-! # The projective Weierstrass model in Theorem A

We use Krull dimension in the numerical invariants. The calculation for the
cubic follows from its affine chart and translation on the group scheme.
-/
open AlgebraicGeometry CategoryTheory WeierstrassProjModel
  WeierstrassCurve.DrinfeldGlobal ACSP.Inversion.ProjectivePair
  ACSP.Inversion.ProjectivePair.Cech
namespace ACSP.WeierstrassBridge
noncomputable section
set_option maxHeartbeats 4800000
variable {k : Type} [Field k] [IsAlgClosed k]

/-- Dimension means Krull dimension, with the harmless value zero for
the empty scheme or infinite dimension. Only nonempty schemes of finite
type over the field enter the abelian variety laws. -/
def geometric (D : AbelianInvariants k) : AbelianInvariants k :=
  krullInvariants D

/-- Keep the actual projective model visible in the conclusion. -/
def projectiveCurve (W : WeierstrassCurve k) : Over (Spec (CommRingCat.of k)) :=
  Over.mk (projModelStrCR W.toProjective)

open scoped Classical CategoryTheory.MonObj in
theorem on_projectiveCurve (D : AbelianInvariants k) (W : WeierstrassCurve k) [W.IsElliptic] :
    let E := projectiveCurve W
    ∃ (_ : GrpObj E) (_ : IsProper E.hom) (_ : GeometricallyIntegral E.hom)
      (u : Multiplicative W.toAffine.Point ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
      (j : Spec (CommRingCat.of W.toAffine.CoordinateRing) ⟶ E.left) (_ : IsOpenImmersion j),
      (geometric D).dim E = 1 ∧ j ≫ E.hom = Spec.map (CommRingCat.ofHom (affineScalars W)) ∧
      ∀ x y h, Spec.map (CommRingCat.ofHom (affineEvaluation W h)) ≫ j =
        (u (.ofAdd (.some x y h))).left := by
  classical
  let V := W.toProjective
  let E := Over.mk (projModelStrCR V)
  have proper : IsProper E.hom := projModelStrCR_isProper V
  have integral : GeometricallyIntegral E.hom :=
    kw_hgi_geometricallyIntegral_of_baseChangeIso W (kw_bc_baseChangeIso W)
  obtain ⟨G,_,one,_⟩ :=
    exists_relativeGroupLaw_one_eq_zeroSect_isPointsEval_of_isElliptic_of_isDomain V
  have hG : (G.one (𝟙 _)).1 = (kwZeroSect k W).1 := (one _).trans (Category.id_comp _)
  obtain ⟨ev,hev,_,coord⟩ :=
    exists_isPointsEval_apply_eq_some_of_eq_comp_zChartInclusion_of_isDomain W G hG
  have h : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := Spec.map_id _
  let := groupScheme G
  obtain ⟨u,j,imm,base,pts⟩ := eval_chart W G _ h (ev k) (hev.1 k) (coord k)
  refine ⟨groupScheme G,proper,integral,u,j,imm,?_,base,pts⟩
  change ((Order.krullDim E.left).unbotD 0).toNat = 1
  rw [weierstrass_dimension (X := E) W j]
  rfl

theorem model (D : AbelianInvariants k) : weierstrassModel (geometric D) := by
  intro W _
  exact ⟨projectiveCurve W,on_projectiveCurve D W⟩

end
end ACSP.WeierstrassBridge

#print axioms ACSP.WeierstrassBridge.model
