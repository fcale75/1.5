import Definitions.Def_WeierstrassCurve_ProjModel
import Mathlib

/-! # The group scheme attached to a natural law on points

Use the representable presheaf of groups on schemes over the base.
The choice of representing isomorphism fixes its multiplication on sections.
See also GoodReductionJacobian.RelativeGroupLaw.grpObjOverMk in
Definitions/Def_AlgebraicGeometry_RelativeGroupLawGrpObj.lean in the FLT project,
which treats a separate definition of the relative law.
-/
open AlgebraicGeometry CategoryTheory NeronModelInfra WeierstrassProjModel
namespace ACSP.WeierstrassBridge
open scoped CategoryTheory.MonObj
noncomputable section

variable {k : Type} [Field k] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of k)}
    (G : RelativeGroupLaw k f)
local notation "Base" => Spec (CommRingCat.of k)

def points : (Over Base)ᵒᵖ ⥤ GrpCat.{0} where
  obj T := @GrpCat.of (SchemeHomOver T.unop.hom f) (G.pointGroup T.unop.hom)
  map {S T} u := by
    letI := G.pointGroup S.unop.hom
    letI := G.pointGroup T.unop.hom
    exact GrpCat.ofHom
      { toFun := schemeHomOverComp u.unop.left (Over.w u.unop)
        map_one' := G.one_natural _ _ _ _
        map_mul' := G.mul_natural _ _ _ _ }
  map_id T := by
    let := G.pointGroup T.unop.hom
    exact GrpCat.hom_ext (MonoidHom.ext fun p => Subtype.ext (Category.id_comp p.1))
  map_comp {S _ U} _ _ := by
    let := G.pointGroup S.unop.hom
    let := G.pointGroup U.unop.hom
    exact GrpCat.hom_ext (MonoidHom.ext fun p => Subtype.ext (Category.assoc _ _ p.1))

def represented : (points G ⋙ forget GrpCat).RepresentableBy (Over.mk f) where
  homEquiv {_T} :=
    { toFun := fun p => ⟨p.left,Over.w p⟩
      invFun := fun p => Over.homMk p.1 p.2
      left_inv := fun _ => Over.OverMorphism.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  homEquiv_comp _ _ := Subtype.ext rfl

@[reducible]
def groupScheme : GrpObj (Over.mk f) := GrpObj.ofRepresentableBy _ (points G) (represented G)

def point {T : Scheme} {t : T ⟶ Base} (a : Over.mk t ⟶ Over.mk f) :
    SchemeHomOver t f := ⟨a.left,Over.w a⟩

theorem point_mul {T : Scheme} {t : T ⟶ Base} (a b : Over.mk t ⟶ Over.mk f) :
    letI := groupScheme G
    point (a * b) = G.mul t (point a) (point b) := by
  let := groupScheme G
  exact ((yonedaGrpObjIsoOfRepresentableBy _ (points G) (represented G)).hom.app
    (Opposite.op (Over.mk t))).hom.map_mul a b

def pointEquiv {T : Scheme} (t : T ⟶ Base) :
    (Over.mk t ⟶ Over.mk f) ≃ SchemeHomOver t f where
  toFun := point
  invFun := fun p => Over.homMk p.1 p.2
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Subtype.ext rfl

end
end ACSP.WeierstrassBridge
