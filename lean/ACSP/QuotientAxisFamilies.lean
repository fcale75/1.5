import ACSP.QuotientReturnSlices
import ACSP.PicardOddSlices

/-! # Realizing the two restrictions by odd descent -/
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

theorem scaled_return (h : q.HomDual w) :
    ∃ n : ℕ, Odd n ∧ ∃ a : Matrix J J ℍ[ℤ], ∀ x : X,
      (q.dualMaps w).ev h (n • x) = q.dualMap (w.powerAction J a (q.isogeny.toPower x)) := by
  obtain ⟨n,o,a,_,e⟩ := Between.spec h
  refine ⟨n * q.isogeny.degree,o.mul q.isogeny.odd,a,fun x => ?_⟩
  have z : q.φ (q.isogeny.toPower x) = q.isogeny.degree • x := q.isogeny.composite _
  have eq : q.dualMap (w.powerAction J a (q.isogeny.toPower x)) =
      n • (q.dualMaps w).ev h (q.φ (q.isogeny.toPower x)) := e _
  rw [eq,z,mul_smul,map_nsmul]

variable (et : oddEtale Z)

omit [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] in
include coord left right comp et in
theorem slices_from_curve : realizedSlices (q := q) (w := w) (v := v) (P := P)
    (embed := embed) S := by
  intro h
  obtain ⟨n,o,a,e⟩ := q.scaled_return w h
  change (fun x => embed ((q.dualMaps w).ev h x)) ∈ slices v P S
  apply descend_odd v P S _ o et
  · intro x
    obtain ⟨z,hz⟩ := q.onto_odd n o x
    exact ⟨q.φ z,hz⟩
  simp only [e]
  exact q.return_slices w v P embed O back coord comp left right S a

variable (axis : J → (E ⟶ Z))
    (inc : ∀ i (x : Points k), u (.ofAdd x) ≫ axis i = v (.ofAdd (q.φ (Pi.single i x))))
    (T : PicardProducts E)

include coord left right comp et inc T in
theorem families_from_curve (inj : Function.Injective embed)
    (onto : ∀ c : A, (∀ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z,
      P.pullClass P (rightTranslate y).left c = c) → c ∈ embed.range) :
    DoubledFamilies v (q.dualMaps w).ev (q.adjoint w) embed P S := by
  let D := q.axes_of_coordinates w v P embed O axis back T left right inc coord comp
  exact D.both S T inj onto (q.slices_from_curve w v P embed O back coord comp left right S et)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
