import ACSP.GeometricDegrees
import ACSP.DualDegreeFromAxes

/-! # The four degrees in the index argument, from one geometric degree -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
open scoped Classical
variable {k J A B : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [Fintype J] [DecidableEq J]
    {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
set_option maxHeartbeats 2600000
open PicardSystem
variable {R : PicardSystem E.left B} (O : OriginClass c R)
    (Q : PicardSystem P.left A) (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p))
variable {C : Type} [AddCommGroup C] {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    {D : AbelianInvariants k} {M : PicardSystem Z.left C} {S : PicardProducts Z}
    (L : AbelianDual D M S)
attribute [local instance] AbelianDual.grp AbelianDual.proper AbelianDual.integral
  AbelianDual.groupW
variable [IsAlgClosed k] [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    (pol : D.principal (X := P) (Q.rep (powerOrigin O Q p)))
    (dim : D.dim P = D.dim Z)
variable [CharP k 2] [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    {I : Type} [Fintype I] [DecidableEq I] (e : J ≃ I)
    (H : GeometricIndex O (fun i : I => axis p prod (e.symm i)) Z)
attribute [local instance] GeometricIndex.groupPic RepresentedIndex.b

def degrees_from_isogenies (pol : D.principal (X := P) (Q.rep (powerOrigin O Q p)))
    (dim : D.dim P = D.dim Z) (law : IsogenyDegrees D)
    (deg : H.index.euler.degree = D.degree)
    (agree : ∀ (r : Matrix I I (curveEnd c)) (f : P ⟶ P) [IsMonHom f],
        endAction c p prod f = matrixOnPoints (r.submatrix e e) → D.degree f = H.data.δ r) :
    GeometricDegrees p prod e H M L.incl L.points where
  degree := D.degree
  length := law.length Z L.B L.dimension.symm
  middle := D.degree
  power := D.degree
  back := D.degree
  pre f hf g hg := by
    rw [deg]
    exact law.comp dim L.dimension.symm f hf g hg
  post := law.comp (dim.trans L.dimension.symm) (L.dimension.trans dim.symm)
  dual_degree f hf _ _ _ g _ ax := by
    rw [deg]
    exact degree_from_restrictions O Q p prod L pol dim f hf g ax
  agree := agree

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
