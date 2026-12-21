import ACSP.QuotientCurveAxes
import ACSP.PicardCurvePower

/-! # Identifying pullback on the dual by the return coordinates -/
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

variable [DecidableEq J] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech
open ProjectivePair.Cech.PicardSystem ProjectivePair.Cech.LocalFrameMap
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
    {Z E : Over (Spec (CommRingCat.of k))} [GrpObj Z] [GrpObj E]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (w : Omega k)
    (v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (P : PicardSystem Z.left A) (embed : q.Dual →+ A)
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R)
set_option maxHeartbeats 4500000

variable (axis : J → (E ⟶ Z)) (back : J → (Z ⟶ E))
    (inc : ∀ i (x : Points k), u (.ofAdd x) ≫ axis i = v (.ofAdd (q.φ (Pi.single i x))))
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))
    (T : PicardProducts E)
    (comp : ∀ j x, embed (q.dualCoordinate j x) = R.pullClass P (back j).left (O.delta x))

omit [Fintype J] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
  [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left] in
include inc coord in
theorem axis_return (i j : J) :
    axis i ≫ back j = if j = i then (𝟙 E)^q.isogeny.degree else 1 := by
  apply proper_ext
  intro x
  obtain ⟨a,rfl⟩ := u.surjective x
  change u (.ofAdd a.toAdd) ≫ _ = _
  rw [← Category.assoc,inc,coord,q.return_forward,Pi.smul_apply]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl,Pi.single_eq_same,ofAdd_nsmul,map_pow,comp_pow,Category.comp_id]
    rfl
  rw [ite_eq_right h,Pi.single_eq_of_ne h,smul_zero,ofAdd_zero,map_one,MonObj.comp_one]

omit [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left] in
include inc coord comp T in
theorem dual_axis (i : J) (y : q.Dual) :
    P.pullClass R (axis i).left (embed y) = O.delta (q.dualForward y i) := by
  obtain ⟨z,rfl⟩ := q.dual_onto y
  have sum : ∑ j, q.dualCoordinate j (z j) = q.dualMap z := by
    change ∑ j, q.dualMap (Pi.single j (z j)) = _
    rw [← map_sum]
    apply congrArg q.dualMap
    funext l
    rw [Finset.sum_apply,Finset.sum_eq_single l,Pi.single_eq_same]
    · exact fun j _ ne => Pi.single_eq_of_ne ne.symm _
    simp
  rw [q.dualForward_map,← sum,map_sum,map_sum,Finset.sum_eq_single i]
  · rw [comp,← R.pull_comp P R,← Over.comp_left,q.axis_return v axis back inc coord,
      ite_eq_left rfl,O.power T,Pi.smul_apply]
  · intro j _ ne
    rw [comp,← R.pull_comp P R,← Over.comp_left,q.axis_return v axis back inc coord,
      ite_eq_right ne,R.at_one]
  simp

def axes_of_coordinates (left : O.realizes w.left.endomorphism)
    (right : O.realizes w.right.endomorphism)
    (inc : ∀ i (x : Points k), u (.ofAdd x) ≫ axis i = v (.ofAdd (q.φ (Pi.single i x))))
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))
    (comp : ∀ j x, embed (q.dualCoordinate j x) = R.pullClass P (back j).left (O.delta x)) :
    CurveAxes q w v P embed O where
  left := left
  right := right
  axis := axis
  points := inc
  dual := q.dual_axis v P embed O axis back inc coord T comp

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
