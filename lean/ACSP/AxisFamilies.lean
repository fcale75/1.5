import ACSP.AxisOpposite
import ACSP.PicardNormalizeSecond

/-! # The doubled families follow from representability in one direction -/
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
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable (inj : Function.Injective embed)
    (onto : ∀ c : A, (∀ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z, P.pullClass P (rightTranslate y).left c = c) →
      c ∈ embed.range)


def realizedSlices : Prop :=
  ∀ h : q.HomDual w, ∃ b : S.C, ∀ x : X,
    S.double.pairValue P b (𝟙 Z) (toBase Z ≫ v (.ofAdd x)) = embed ((q.dualMaps w).ev h x)

include D T inj onto in
theorem CurveAxes.both (oneSide : realizedSlices (q := q) (w := w) (v := v) (P := P)
    (embed := embed) S) :
    DoubledFamilies v (q.dualMaps w).ev (q.adjoint w) embed P S := by
  apply D.families S T inj onto
  intro h
  obtain ⟨b,hb⟩ := oneSide h
  have zero : S.double.pairValue P b (𝟙 Z) 1 = 0 := by
    simpa only [ofAdd_zero,map_one,MonObj.comp_one,map_zero] using hb 0
  obtain ⟨c,norm,e⟩ := normalize_second b zero
  have first (x : X) := (e (v (.ofAdd x))).trans (hb x)
  obtain ⟨g,other⟩ := norm.other v embed inj onto
  have eq := q.dual_of_traces w h g (D.opposite S T c norm _ _ first other)
  rw [eq] at other
  exact ⟨c,first,other⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
