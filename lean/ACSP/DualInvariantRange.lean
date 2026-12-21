import ACSP.ReturnCurveDual
import ACSP.ClosedDual
import ACSP.OddEtaleReduced

/-! # The image of the dual on geometric points is intrinsic -/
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
set_option maxHeartbeats 3500000

attribute [local instance] PicardProducts.c PicardProducts.a
open OddCohomology
variable (back : J → (Z ⟶ E)) (T : PicardProducts E)
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))

variable [DecidableEq J] (S : PicardProducts Z) (axis : J → (E ⟶ Z))
    (inc : ∀ i (x : Points k), u (.ofAdd x) ≫ axis i = v (.ofAdd (q.φ (Pi.single i x))))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable [Nonempty J] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (f : q.Dual →+ A)
    (comp : ∀ j x, f (q.dualCoordinate j x) = R.pullClass P (back j).left (O.delta x))

include coord comp S inc T in
theorem dual_range (charts : curveCharts u R.rep O.base) (a : A) :
    a ∈ f.range ↔ ∀ x : pt ⟶ Z, P.pullClass P (rightTranslate x).left a = a := by
  have := SquareZero.comm_of_points v
  obtain ⟨g,_,eq,onto⟩ := q.invariant_dual v P O back T coord S axis inc charts
    (SquareZero.odd_etale_reduced Z)
  have sum (y : J → Points k) : ∑ j, q.dualCoordinate j (y j) = q.dualMap y := by
    change ∑ j, q.dualMap (Pi.single j (y j)) = _
    rw [← map_sum]
    apply congrArg q.dualMap
    funext l
    rw [Finset.sum_apply,Finset.sum_eq_single l,Pi.single_eq_same]
    · exact fun j _ ne => Pi.single_eq_of_ne ne.symm _
    simp
  constructor
  · rintro ⟨z,rfl⟩ x
    obtain ⟨y,rfl⟩ := q.dual_onto z
    rw [← sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have := q.back_hom v back coord j
    rw [comp,← R.pull_comp P P,← Over.comp_left,translate_natural,Over.comp_left,
      R.pull_comp R P,OriginClass.delta,R.difference_fixed T]
  intro h
  obtain ⟨z,rfl⟩ := onto a h
  obtain ⟨y,rfl⟩ := q.dual_onto z
  refine ⟨q.dualMap y,?_⟩
  rw [← sum,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j _ => (comp j _).trans (eq j _).symm)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
