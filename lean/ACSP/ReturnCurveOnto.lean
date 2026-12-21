import ACSP.ReturnCurveTorsion
import ACSP.CurveInvariantReturn

/-! # Translation-invariant classes on the quotient come from the dual -/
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
set_option maxHeartbeats 1500000

attribute [local instance] PicardProducts.c PicardProducts.a
open OddCohomology
variable (back : J → (Z ⟶ E)) (T : PicardProducts E)
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))

variable [DecidableEq J] (S : PicardProducts Z) (axis : J → (E ⟶ Z))
    (inc : ∀ i (x : Points k), u (.ofAdd x) ≫ axis i = v (.ofAdd (q.φ (Pi.single i x))))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (f : q.Dual →+ A) (inj : Function.Injective f)
    (compat : ∀ y, f (q.dualMap y) = curveSum P O back T y)
    (et : oddEtale Z)

include coord S inc inj compat et in
theorem curve_onto (a : A) (fix : ∀ x : pt ⟶ Z,
    P.pullClass P (rightTranslate x).left a = a) : a ∈ f.range := by
  obtain ⟨y,h⟩ := q.invariant_return v P O back T coord S axis inc a fix
  choose r hr using fun i => HamiltonCurve.divide_odd q.isogeny.odd (y i)
  have eq : q.isogeny.degree • r = y := funext hr
  let j : OddIndex := ⟨q.isogeny.degree,q.isogeny.odd⟩
  have hz : P.pullClass P (times Z j) (a - f (q.dualMap r)) = 0 := by
    change P.pullClass P ((𝟙 Z)^q.isogeny.degree).left _ = 0
    rw [map_sub,h,compat,q.curveSum_power v P O back T coord,eq,sub_self]
  obtain ⟨b,hb⟩ := q.curve_torsion v P O back T coord f inj compat et j _ hz
  exact ⟨b + q.dualMap r,by rw [map_add,hb,sub_add_cancel]⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
