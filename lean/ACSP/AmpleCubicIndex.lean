import ACSP.AmpleProductIndex
import ACSP.ProjectiveIndexLaws
import ACSP.AmpleAxes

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


/-- I.1 is used on the cubic, its finite powers, and their finite étale images. -/
structure AmpleOnPowers (E : Over (Spec (CommRingCat.of k))) [GrpObj E] : Prop where
  curve : AmpleOn E
  power : ∀ {J : Type} [Fintype J] [DecidableEq J]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left] (p : J → (Y ⟶ E)) [∀ i, IsMonHom (p i)],
    IsLimit (Fan.mk (f := fun _ : J => E) Y p) → AmpleOn Y

theorem AmpleInputs.onPowers (laws : AmpleInputs k) (E : Over (Spec (CommRingCat.of k))) [GrpObj E] :
    AmpleOnPowers E where
  curve := laws.restrictTo E
  power := by
    intro J _ _ Y _ _ _ p _ prod
    exact laws.restrictTo Y

include T in
theorem ample_cubic_index_on_powers (law : AmpleOnPowers E)
    (univ : poincareExistence k) (one : numericalDimension E = 1)
    (pol : (invariants k).principal (X := E) (R.rep O.base)) (charts : curveCharts u R.rep O.base) :
    projectiveIndexLaws O := by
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
  obtain ⟨D₀⟩ := law.curve.dual R T
  have dil := Snapper.cubic_dilation D₀ u ((law.curve.here ⟨_,pol.1⟩).rr R T D₀) _ pol one
  let degrees := power_degree O T (law.curve.principal_law univ R _ pol dil) one pol p prod
  refine ⟨?_,fun amp => ?_⟩
  · intro f fin et sur
    obtain ⟨a,_,_,h,_⟩ := reverse_ample Q W products _ principal.1
      (powerOrigin_symmetric O Q p symm) (finite_multiplication p degrees rfl) f
    exact ⟨_,h⟩
  obtain ⟨H,deg,agree⟩ := ACSP.Polarization.ample_product_index O Q p prod e T (law.power p prod) univ dim principal symm
    degrees rfl products W amp
  refine ⟨H,?_⟩
  intro f _ fin et sur M _ P S
  obtain ⟨L⟩ := law.curve.dual P S
  obtain ⟨D⟩ := law.curve.dual Q products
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
    exact ample_degree_from_axes O Q p prod L principal dimZ D (law.power p prod) symm
      (power_dilation p degrees rfl dim) (finite_multiplication p degrees rfl) a fin' et' sur' g ax

include T in
theorem ample_cubic_index (law : AmpleInputs k)
    (univ : poincareExistence k) (one : numericalDimension E = 1)
    (pol : (invariants k).principal (X := E) (R.rep O.base)) (charts : curveCharts u R.rep O.base) :
    projectiveIndexLaws O :=
  ample_cubic_index_on_powers O T (law.onPowers E) univ one pol charts

end
end ACSP.Polarization
