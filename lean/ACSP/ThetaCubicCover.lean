import ACSP.ThetaPrincipalCover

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



variable {J : Type} [Fintype J]
    {Y Z : Over (Spec (CommRingCat.of k))} [GrpObj Y] [GrpObj Z]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]

include T in
theorem cubic_cover (pic : picardVarieties k)
    (H : CubicAffine E.hom (fun x => (u (.ofAdd x)).left))
    (charts : curveCharts u R.rep O.base) (p : J → (Y ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) Y p))
    (f : Y ⟶ Z) [IsMonHom f] [Flat f.left]
    (onto : Function.Surjective (onPoints f))
    {K : AddSubgroup (J → Points k)} (quot : translationQuotient f (labels u p prod) K)
    (n : ℕ) (odd : Odd n) (kill : ∀ z ∈ K, n • z = 0) :
    oddPrincipalCover Z := by
  have := SquareZero.comm_of_points u
  have := SquareZero.comm_of_points (labels u p prod)
  obtain ⟨A,ag,Q,⟨products⟩⟩ := pic Y
  have reps := R.representatives T.double T.triple (T.universal.faces R T.double T.triple) u
  have symm : R.pullClass R (inverseMap E) O.base = O.base :=
    curve_symmetric u R.rep O.base reps charts
  have pol := ACSP.OriginDivisor.principal O T H charts
  have principal : (invariants k).principal (X := Y) (Q.rep (powerOrigin O Q p)) :=
    (product p prod).principal R Q O.base pol
  obtain ⟨g,pg⟩ := quotient_return f (labels u p prod) quot kill
  have := proper_surjective f onto
  have hg : IsMonHom g := descend_group_law f g (by rw [pg]; exact power_hom _)
  exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,A,ag,Q,products,
    powerOrigin O Q p,f,inferInstance,g,hg,n,principal,
    powerOrigin_symmetric O Q p symm,odd,pg,quotient_second f g pg onto⟩

end
end ACSP.Polarization
