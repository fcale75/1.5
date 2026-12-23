import ACSP.EulerAxisDegree
import ACSP.EulerProductIndex
import ACSP.CubicPowerDegrees

/-! # The index on the cubic power with Euler characteristic scaling proved -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3400000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
open Inversion.Index
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  PicardProducts.c PicardProducts.a DualVariety.groupW GeometricIndex.groupPic RepresentedIndex.b
variable {C : Type} [AddCommGroup C]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R) (T : PicardProducts E)


include T in
theorem picard_cubic_index (law : PicardIndexInputs k)
    (univ : poincareExistence k) (one : numericalDimension E = 1)
    (pol : (invariants k).principal (X := E) (R.rep O.base)) (charts : curveCharts u R.rep O.base) :
    geometricIndexLaws O := by
  let pic := LineHom.picardGroupFunctor
  have := SquareZero.comm_of_points u
  have reps := R.representatives T.double T.triple (T.universal.faces R T.double T.triple) u
  have symm : R.pullClass R (inverseMap E) O.base = O.base :=
    curve_symmetric u R.rep O.base reps charts
  intro J I _ _ _ _ Y _ _ _ p _ prod e Z _ _ _
  have := SquareZero.comm_of_points (labels u p prod)
  obtain ⟨A,ag,Q,⟨products⟩⟩ := pic.varieties univ Y
  obtain ⟨B,b,⟨W⟩⟩ := pic.classes Z.left
  have dim : (invariants k).dim Y = Fintype.card J :=
    (group_power_dimension E p prod).trans (by rw [show ((Order.krullDim E.left).unbotD 0).toNat = 1 from one,_root_.mul_one])
  have principal : (invariants k).principal (X := Y) (Q.rep (powerOrigin O Q p)) :=
    (product p prod).principal R Q O.base pol
  let degrees := power_degree O T (law.index_law univ E) one pol p prod
  obtain ⟨H,deg,agree⟩ := ACSP.Polarization.product_geometric_index O Q p prod e T law univ dim principal symm
    degrees rfl products W
  refine ⟨H,?_⟩
  intro f _ fin et sur M _ P S
  obtain ⟨L⟩ := law.dual P S
  obtain ⟨D⟩ := law.dual Q products
  have iso := (predicates k).isogenies
  obtain ⟨A₁,a₁,⟨R₁⟩⟩ := pic.classes L.B.left
  obtain ⟨A₂,a₂,⟨R₂⟩⟩ := pic.classes (E ⨯ L.B).left
  have dimZ : numericalDimension Y = numericalDimension Z := congrArg
    (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
  refine ⟨L.B,L.grp,L.proper,inferInstance,A₁,A₂,L.W,a₁,a₂,L.groupW,R₁,R₂,
    L.points,L.incl,L.inj,L.image,L.closed,
    ⟨{
      degree := (invariants k).degree
      length := iso.length Z L.B L.dimension.symm
      middle := (invariants k).degree
      power := (invariants k).degree
      back := (invariants k).degree
      pre := ?_
      post := iso.comp (dimZ.trans L.dimension.symm) (L.dimension.trans dimZ.symm)
      dual_degree := ?_
      agree := agree }⟩⟩
  · intro a ha b hb
    rw [deg]
    exact iso.comp dimZ L.dimension.symm a ha b hb
  · intro a ha fin' et' sur' g _ ax
    rw [deg]
    exact degree_from_axes O Q p prod L principal dimZ D law symm
      (finite_multiplication p degrees rfl) a fin' et' sur' g ax

theorem picard_cubic (laws : PicardIndexInputs k) (model : weierstrassModel (invariants k))
    (univ : poincareExistence k) : geometricCubic k := by
  obtain ⟨X,grp,pr,geom,v,j,op,dim,base,points⟩ := model (HamiltonCurve.E k)
  have := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  let H := affineModel v j base points
  refine ⟨X,grp,pr,geom,v,j,op,base,points,curveEnd.rank_bound v H,?_⟩
  intro A _ Q S B charts
  have pol := ACSP.OriginDivisor.principal B S H charts
  exact ⟨(HasDual.principalClosed laws.dual).on_curve B S pol,picard_cubic_index B S laws univ dim pol charts⟩

end
end ACSP.Polarization


