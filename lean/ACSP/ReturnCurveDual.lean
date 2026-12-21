import ACSP.ReturnCurveOnto
import ACSP.DeckCurveSymmetry

/-! # The invariant classes and the Tate dual, starting from the charts of the cubic -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
variable [Fintype J] [IsAlgClosed k]

open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech
open ProjectivePair.Cech.PicardSystem ProjectivePair.Cech.LocalFrameMap
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
    {Z E : Over (Spec (CommRingCat.of k))} [GrpObj Z] [GrpObj E]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (P : PicardSystem Z.left A)
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R)
set_option maxHeartbeats 1500000

attribute [local instance] PicardProducts.c PicardProducts.a
open OddCohomology
variable (back : J → (Z ⟶ E)) (T : PicardProducts E)
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))

variable [DecidableEq J] (S : PicardProducts Z) (axis : J → (E ⟶ Z))
    (inc : ∀ i (x : Points k), u (.ofAdd x) ≫ axis i = v (.ofAdd (q.φ (Pi.single i x))))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

include T in
theorem origin_values (charts : curveCharts u R.rep O.base) :
    curveValues u (fun x => R.rep (O.delta x)) := by
  have := SquareZero.comm_of_points u
  have cube := T.universal.faces R T.double T.triple
  have reps := R.representatives T.double T.triple cube u
  obtain ⟨sections,ev⟩ := sections_of_charts u R.rep O.base reps charts
  exact curveValues_of_coordinates u R.rep O.base sections ev reps (T.values R O.base)
    (fun g => ⟨R.comparison R g.left O.base⟩) (curve_symmetric u R.rep O.base reps charts)

variable [Nonempty J] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
include coord S inc T in
theorem invariant_dual (charts : curveCharts u R.rep O.base) (et : oddEtale Z) :
    ∃ f : q.Dual →+ A, Function.Injective f ∧
      (∀ i x, f (q.dualCoordinate i x) = R.pullClass P (back i).left (O.delta x)) ∧
      ∀ a : A, (∀ x : pt ⟶ Z, P.pullClass P (rightTranslate x).left a = a) → a ∈ f.range := by
  obtain ⟨f,inj,h⟩ := q.curve_embedding v P O back T coord S (origin_values O T charts) et
  refine ⟨f,inj,?_,q.curve_onto v P O back T coord S axis inc f inj h et⟩
  exact fun i x => (h (Pi.single i x)).trans (curveSum_single P O back T i x)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
