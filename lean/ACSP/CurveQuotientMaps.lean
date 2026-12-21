import ACSP.CurveQuotientPoints
import ACSP.OddEtaleReduced
import ACSP.CommutativePoints

/-! # Both sets of maps on the quotient follow from the product and the quotient property -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)
    {E Y Z : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y] [GrpObj Z]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (p : J → (Y ⟶ E)) [∀ i, IsMonHom (p i)]
    (product : IsLimit (Fan.mk (f := fun _ : J => E) Y p))
    (π₀ : Y ⟶ Z) [IsMonHom π₀]
    (onto : Function.Surjective (onPoints π₀))
    (ker : pointKernel π₀ (CurveMap.labels c p product) = B.subgroup)
    (quot : translationQuotient π₀ (CurveMap.labels c p product) B.subgroup)
set_option maxHeartbeats 2100000
namespace CurveMap
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable [DecidableEq J] [IsAlgClosed k] [IsProper Y.hom] [AlgebraicGeometry.IsReduced Y.left]
    [IsProper Z.hom] [AlgebraicGeometry.IsReduced Z.left]

include onto ker quot in
theorem maps :
    ∃ (v : Multiplicative X ≃* (pt ⟶ Z)) (axis : J → (E ⟶ Z)) (back : J → (Z ⟶ E)),
      (∀ x, labels c p product (.ofAdd x) ≫ π₀ = v (.ofAdd (q.φ x))) ∧
      (∀ j (x : Points k), c (.ofAdd x) ≫ axis j = v (.ofAdd (q.φ (Pi.single j x)))) ∧
      (∀ j (x : X), v (.ofAdd x) ≫ back j = c (.ofAdd (q.isogeny.toPower x j))) ∧
      oddEtale Z ∧ IsFinite π₀.left ∧ Etale π₀.left ∧ Surjective π₀.left := by
  obtain ⟨v,hv⟩ := quotient_points q c p product π₀ onto ker
  have := SquareZero.comm_of_points v
  let U := labels c p product
  have := SquareZero.comm_of_points U
  have et := SquareZero.odd_etale_reduced Z
  have kill (z : J → Points k) (hz : q.φ z = 0) : q.isogeny.degree • z = 0 := by
    rw [← q.return_forward,hz,map_zero]
  have finite := realized_quotient π₀ U v q.φ hv (q.ker.symm ▸ quot) q.onto
    q.isogeny.odd kill
    (SquareZero.odd_etale_reduced Y) et
  have : Etale π₀.left := finite.2.1
  obtain ⟨r,_,_,hr⟩ := q.geometric_coordinates π₀ U v hv quot c p
    (fun z i => coordinate c p product (.ofAdd z) i)
  refine ⟨v,fun i => axis p product i ≫ π₀,r,hv,?_,hr,et,finite⟩
  intro i x
  rw [← Category.assoc,on_axis,hv]

end CurveMap
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
