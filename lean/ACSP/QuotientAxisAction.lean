import ACSP.QuotientAxisFamilies
import ACSP.PointMapOddDescent

/-! # All integral endomorphisms act on the quotient scheme -/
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

variable (axis : J → (E ⟶ Z))
    (inc : ∀ i (x : Points k), u (.ofAdd x) ≫ axis i = v (.ofAdd (q.φ (Pi.single i x))))
    (et : oddEtale Z)

omit [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] in
include left right inc coord et in
theorem integral_point_map (h : q.integralRing w) :
    (fun x => q.action w h x) ∈ pointMaps v v := by
  obtain ⟨n,o,a,_,e⟩ := value_spec h
  apply pointMaps_odd v v _ (o.mul q.isogeny.odd) et
  · intro x
    obtain ⟨z,hz⟩ := q.onto_odd _ (o.mul q.isogeny.odd) x
    exact ⟨q.φ z,hz⟩
  let y (x : X) := w.powerAction J a (q.isogeny.toPower x)
  let r (i : J) (x : X) := q.φ (Pi.single i (y x i))
  have one (i : J) : r i ∈ pointMaps v v := by
    obtain ⟨f,hf⟩ := q.return_row w v O back coord left right a i
    refine ⟨f ≫ axis i,fun x => ?_⟩
    rw [← Category.assoc,hf,inc]
  have m := (pointMaps v v).sum_mem (t := Finset.univ) (fun j _ => one j)
  convert m using 1
  funext x
  have z : q.φ (q.isogeny.toPower x) = q.isogeny.degree • x := q.isogeny.composite _
  have eq : q.φ (y x) = n • q.action w h (q.φ (q.isogeny.toPower x)) := e _
  rw [Finset.sum_apply,mul_smul,map_nsmul,← z,← eq]
  change q.φ (y x) = ∑ j, q.φ (Pi.single j (y x j))
  rw [← map_sum]
  apply congrArg q.φ
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i,Pi.single_eq_same]
  · exact fun j _ ne => Pi.single_eq_of_ne ne.symm _
  simp

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
