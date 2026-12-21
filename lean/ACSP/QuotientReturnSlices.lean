import ACSP.QuotientAxisReturn
import ACSP.AxisFamilies
import ACSP.PicardSlices

/-! # Integral matrices as sums of pullbacks from the elliptic curve -/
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

variable (back : J → (Z ⟶ E))
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))
    (comp : ∀ j x, embed (q.dualCoordinate j x) = R.pullClass P (back j).left (O.delta x))
    (left : O.realizes w.left.endomorphism)
    (right : O.realizes w.right.endomorphism)
    (S : PicardProducts Z)

omit [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
  [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
  [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] in
include coord left right in
theorem return_row (a : Matrix J J ℍ[ℤ]) (i : J) :
    (fun x => w.powerAction J a (q.isogeny.toPower x) i) ∈ pointMaps v u := by
  let r (j : J) (x : X) := w.integral (a i j) (q.isogeny.toPower x j)
  have one (j : J) : r j ∈ pointMaps v u :=
    O.act_on_map v w left right (a := fun x => q.isogeny.toPower x j)
      ⟨back j,coord j⟩ (a i j)
  have m := (pointMaps v u).sum_mem (t := Finset.univ) (fun j _ => one j)
  convert m using 1
  funext x
  rw [Finset.sum_apply]
  rfl

omit [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
  [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
  [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] in
include coord left right comp in
theorem return_slices (a : Matrix J J ℍ[ℤ]) :
    (fun x => embed (q.dualMap (w.powerAction J a (q.isogeny.toPower x)))) ∈ slices v P S := by
  let y (x : X) := w.powerAction J a (q.isogeny.toPower x)
  let r (i : J) (x : X) := embed (q.dualCoordinate i (y x i))
  have one (j : J) : r j ∈ slices v P S := by
    have e := O.from_maps v P S (back j) (q.return_row w v O back coord left right a j)
    unfold r
    simp only [comp]
    exact e
  have m := (slices v P S).sum_mem (t := Finset.univ) (fun j _ => one j)
  convert m using 1
  funext x
  rw [Finset.sum_apply]
  change embed (q.dualMap (y x)) = ∑ j, embed (q.dualMap (Pi.single j (y x j)))
  rw [← map_sum,← map_sum]
  congr 2
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i,Pi.single_eq_same]
  · exact fun j _ ne => Pi.single_eq_of_ne ne.symm _
  simp

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
