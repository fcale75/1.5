import ACSP.DualQuotientSymmetric
import ACSP.PicardMixedDifference
import ACSP.PicardCurveTests

/-! # The integer traces are degrees of restrictions to the elliptic curve -/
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


structure CurveAxes where
  left : O.realizes w.left.endomorphism
  right : O.realizes w.right.endomorphism
  axis : J → (E ⟶ Z)
  points : ∀ (i : J) (x : Points k), u (.ofAdd x) ≫ axis i =
    v (.ofAdd (q.φ (Pi.single i x)))
  dual : ∀ (i : J) (y : q.Dual), P.pullClass R (axis i).left (embed y) =
    O.delta (q.dualForward y i)

variable {q w v P embed O} (D : CurveAxes q w v P embed O)
    (S : PicardProducts Z) (T : PicardProducts E)
include D S T in
theorem CurveAxes.traces (a : A) (f : X →+ q.Dual)
    (tr : ∀ x, P.pullClass P (rightTranslate (v (.ofAdd x))).left a - a = embed (f x)) :
    w.integerTraces (q.pullToPower f) := by
  intro i j g test
  obtain ⟨h,hh,act,adj⟩ := O.test_map w D.left D.right test
  have hom (r : J) : IsMonHom (D.axis r) := by
    apply SquareZero.hom_of_labels u v (D.axis r)
      (AddMonoidHom.mk' (fun x => q.φ (Pi.single r x)) (by
        intro x y
        rw [Pi.single_add,map_add]))
    exact D.points r
  have hi := hom i
  have hj := hom j
  obtain ⟨n,deg⟩ := O.degree T (P.deviation R a (D.axis i) (h ≫ D.axis j))
  refine ⟨n,AddMonoidHom.ext fun x => ?_⟩
  have e := mixed_difference v P S R a (D.axis i) (h ≫ D.axis j) (u (.ofAdd x))
  rw [deg,← Category.assoc,act,D.points,D.points,tr,tr,D.dual,
    Over.comp_left,P.pull_comp R R,D.dual,adj,← O.add T] at e
  exact (O.injective e.symm).trans (AddMonoid.End.intCast_apply n x).symm

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
