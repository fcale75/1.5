import ACSP.ReturnCurveClass
import ACSP.DeckDetectTrivial

/-! # Comparison of the two characters before passage to the dual quotient -/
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
set_option maxHeartbeats 1250000

attribute [local instance] PicardProducts.c PicardProducts.a
open OddCohomology
variable (back : J → (Z ⟶ E)) (T : PicardProducts E)
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))

    (S : PicardProducts Z)
    (formula : curveValues u (fun x => R.rep (O.delta x)))
variable [DecidableEq J] [Nonempty J]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
local notation "L" => curveSum P O back T

include coord S formula in
theorem stable_curveSum (w : OddPlace F) (z : standardGroup (I := I) w)
    (y : J → Points k) : q.stable v w z (P.rep ((L) y)) (q.test w z (q.dualMap y)) := by
  have := SquareZero.comm_of_points v
  let D (t : J → Points k) := q.stable v w z (P.rep ((L) t)) (q.test w z (q.dualMap t))
  have add (x y : J → Points k) (a : D x) (b : D y) : D (x+y) := by
    unfold D
    rw [map_add,map_add,map_add]
    exact stable.add q v w z
      (P.representatives S.double S.triple (S.universal.faces P S.double S.triple) v) a b
  obtain ⟨m,odd,h⟩ := power_odd y
  have one (i : J) (x : Points k) (hx : m • x = 0) : D (Pi.single i x) := by
    apply primary_induction (fun t => D (Pi.single i t)) _ _ odd x hx
    · intro a b ha hb
      rw [Pi.single_add]
      exact add _ _ ha hb
    intro p n prime op t ht
    let _ : Fact p.Prime := ⟨prime⟩
    let j : OddIndex := ⟨p^n,op.pow⟩
    have := q.back_hom v back coord i
    have d := q.coordinate_divisor w z i op ht
    have a := formula p n op t _ ht (q.coordinate_killed w z i j) _ d
    unfold D
    rw [curveSum_single]
    exact q.stable_of_level v w z (j := j)
      (a.map (back i) (R.comparison P (back i).left (O.delta t))
        (coord i _) (q.divided_killed w z j))
  have zero : D 0 := by simpa using one (Classical.arbitrary J) 0 (smul_zero _)
  have e : (∑ i, Pi.single i (y i)) = y := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i,Pi.single_eq_same]
    · exact fun j _ ne => Pi.single_eq_of_ne ne.symm _
    simp
  change D y
  rw [← e]
  exact Finset.sum_induction _ D add zero (fun i _ => one i _ (congrFun h i))

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
