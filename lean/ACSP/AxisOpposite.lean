import ACSP.AxisPolarization
import ACSP.PicardCurveRestrictions
import ACSP.DualFromCurveTests

/-! # The second restriction follows from the first -/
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

attribute [local instance] PicardProducts.c PicardProducts.a
variable {q w v P embed O} (D : CurveAxes q w v P embed O)
    (S : PicardProducts Z) (T : PicardProducts E)
include D T in
theorem CurveAxes.opposite (b : S.C) (norm : normalized P S.double b)
    (f z : X →+ q.Dual)
    (first : ∀ x : X, S.double.pairValue P b (𝟙 Z) (toBase Z ≫ v (.ofAdd x)) = embed (f x))
    (second : ∀ x : X, S.double.pairValue P b (toBase Z ≫ v (.ofAdd x)) (𝟙 Z) = embed (z x)) :
    w.oppositeTraces (q.pullToPower f) (q.pullToPower z) := by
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
  obtain ⟨n,deg⟩ := O.degree T (S.double.pairValue R b (D.axis i) (h ≫ D.axis j))
  refine ⟨n,AddMonoidHom.ext fun x => ?_⟩
  have e := norm.curve R (D.axis i) (h ≫ D.axis j) (u (.ofAdd x))
  rw [deg,← Category.assoc (u (.ofAdd x)) h,act,D.points,D.points,first,second,D.dual,
    Over.comp_left,P.pull_comp R R,D.dual,adj,← O.add T] at e
  exact (O.injective e.symm).trans (AddMonoid.End.intCast_apply n x).symm

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
