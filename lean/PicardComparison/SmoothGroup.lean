module
public import Mathlib.AlgebraicGeometry.Group.Smooth
import all Mathlib.AlgebraicGeometry.Group.Smooth

open AlgebraicGeometry CategoryTheory
namespace ACSP

/-- A reduced group locally of finite type over an algebraically closed field is smooth. -/
public theorem smooth_group {k : Type} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [LocallyOfFiniteType X.hom]
    [IsReduced X.left] : Smooth X.hom := by
  let : GrpObj (Over.mk X.hom) := inferInstanceAs (GrpObj X)
  exact smooth_of_grpObj_of_isAlgClosed X.hom

end ACSP
#print axioms ACSP.smooth_group
