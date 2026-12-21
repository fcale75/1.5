import ACSP.PicardCurvePower
import ACSP.HomOfPoints
import ACSP.DeckCurvePullback

/-! # The sum of the degree zero classes pulled back along the return isogeny -/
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
set_option maxHeartbeats 780000

attribute [local instance] PicardProducts.c PicardProducts.a
open OddCohomology
variable (back : J → (Z ⟶ E)) (T : PicardProducts E)
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))

def curveSum : (J → Points k) →+ A :=
  AddMonoidHom.mk' (fun y => ∑ i, R.pullClass P (back i).left (O.delta (y i))) (by
    intro x y
    simp only [Pi.add_apply,O.add T,map_add,Finset.sum_add_distrib])

local notation "L" => curveSum P O back T

omit [GrpObj Z] [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left] in
theorem curveSum_single [DecidableEq J] (i : J) (x : Points k) :
    (L) (Pi.single i x) = R.pullClass P (back i).left (O.delta x) := by
  have h : O.delta 0 = 0 := map_zero (AddMonoidHom.mk' O.delta (O.add T))
  change (∑ j : J, R.pullClass P (back j).left (O.delta ((Pi.single i x : J → Points k) j))) = _
  rw [Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne,h,map_zero]
  simp

omit [Fintype J] [AlgebraicGeometry.IsIntegral E.left] in
include coord in
theorem back_hom (i : J) : IsMonHom (back i) :=
  SquareZero.hom_of_labels v u (back i)
    ((Pi.evalAddMonoidHom _ i).comp q.isogeny.toPower) (coord i)

include coord in
theorem curveSum_power (n : ℕ) (y : J → Points k) :
    P.pullClass P ((𝟙 Z)^n).left ((L) y) = (L) (n • y) := by
  change P.pullClass P ((𝟙 Z)^n).left (∑ i, R.pullClass P (back i).left (O.delta (y i))) =
    ∑ i, R.pullClass P (back i).left (O.delta (n • y i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have := q.back_hom v back coord i
  have e : ((𝟙 Z)^n) ≫ back i = back i ≫ ((𝟙 E)^n) := by
    rw [pow_comp,comp_pow,Category.id_comp,Category.comp_id]
  rw [← R.pull_comp P P,← Over.comp_left,e,Over.comp_left,R.pull_comp R P,O.power T]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
