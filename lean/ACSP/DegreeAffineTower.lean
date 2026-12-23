import ACSP.RankDomainTower
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Ranks of composites on integral affine schemes -/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
variable {X Y Z T : Scheme.{0}}

variable [IsAffine X] [IsAffine Y] [IsAffine Z]
  (f : X ⟶ Y) (g : Y ⟶ Z)
  [IsFinite f] [Flat f] [IsFinite g] [Flat g]

theorem affine_rank (y : Y) :
    f.finrank y = f.appTop.hom.finrank (Y.isoSpec.hom y) := by
  have sq : IsPullback X.isoSpec.inv (Spec.map f.appTop) f Y.isoSpec.inv := by
    apply IsPullback.of_horiz_isIso
    constructor
    rw [← cancel_epi X.isoSpec.hom,Iso.hom_inv_id_assoc,← Category.assoc]
    change f = (X.toSpecΓ ≫ Spec.map f.appTop) ≫ Y.isoSpec.inv
    rw [← Scheme.toSpecΓ_naturality,Category.assoc]
    change f = f ≫ Y.isoSpec.hom ≫ Y.isoSpec.inv
    rw [Iso.hom_inv_id,Category.comp_id]
  have e := Scheme.Hom.finrank_of_isPullback _ _ _ _ sq (Y.isoSpec.hom y)
  rw [← Scheme.Hom.comp_apply,Iso.hom_inv_id,Scheme.Hom.finrank_SpecMap_eq_finrank
    f.finite_appTop f.flat_appTop] at e
  exact e.symm

theorem affine_tower [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral Z] [Surjective f] (y : Y) (z : Z) :
    (f ≫ g).finrank z = f.finrank y * g.finrank z := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  rw [affine_rank,affine_rank f,affine_rank g,Scheme.Hom.comp_appTop]
  exact rank_tower g.appTop.hom f.appTop.hom (f.app_injective ⊤) _ _

end
end ACSP.FiniteDegree
