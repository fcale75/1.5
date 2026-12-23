import ACSP.GeometricDegreeConstruction
import ACSP.DegreeOfPowerProduct
import ACSP.TheoremAFromCubic

/-! # The index and degree laws for the cubic from general abelian variety theorems -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
attribute [local instance] AbelianDual.grp AbelianDual.proper AbelianDual.integral
  PicardProducts.c PicardProducts.a AbelianDual.groupW GeometricIndex.groupPic RepresentedIndex.b
variable {k C : Type} [Field k] [CharP k 2] [IsAlgClosed k] [AddCommGroup C]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R) (T : PicardProducts E)
    {D : AbelianInvariants k}

include T in
theorem geometric_index_of_abelian_laws (law : AbelianLaws D) (pic : PicardFunctor)
    (univ : poincareExistence k) (one : D.dim E = 1)
    (pol : D.principal (X := E) (R.rep O.base)) (charts : curveCharts u R.rep O.base) :
    geometricIndexLaws O := by
  have := SquareZero.comm_of_points u
  have reps := R.representatives T.double T.triple (T.universal.faces R T.double T.triple) u
  have symm : R.pullClass R (inverseMap E) O.base = O.base :=
    curve_symmetric u R.rep O.base reps charts
  intro J I _ _ _ _ Y _ _ _ p _ prod e Z _ _ _
  have := SquareZero.comm_of_points (labels u p prod)
  obtain ⟨A,ag,Q,⟨products⟩⟩ := pic.varieties univ Y
  obtain ⟨B,b,⟨W⟩⟩ := pic.classes Z.left
  have product := law.products p prod
  have dim : D.dim Y = Fintype.card J := by rw [product.dimension,one,_root_.mul_one]
  have principal : D.principal (X := Y) (Q.rep (powerOrigin O Q p)) :=
    product.principal R Q O.base pol
  obtain ⟨H,deg,agree⟩ := product_geometric_index O Q p prod e T (law.index Y)
    (law.index Z) law.cover dim principal symm (law.power one p prod) rfl products W
  refine ⟨H,?_⟩
  intro f _ fin et sur M _ P S
  obtain ⟨L⟩ := law.dual P S
  obtain ⟨A₁,a₁,⟨R₁⟩⟩ := pic.classes L.B.left
  obtain ⟨A₂,a₂,⟨R₂⟩⟩ := pic.classes (E ⨯ L.B).left
  have dimZ := (law.cover f fin et sur).dimension
  exact ⟨L.B,L.grp,L.proper,inferInstance,A₁,A₂,L.W,a₁,a₂,L.groupW,R₁,R₂,
    L.points,L.incl,L.inj,L.image,L.closed,
    ⟨degrees_from_isogenies O Q p prod L e H principal dimZ law.degrees deg agree⟩⟩

end
end ACSP.Inversion.ProjectivePair.Cech
