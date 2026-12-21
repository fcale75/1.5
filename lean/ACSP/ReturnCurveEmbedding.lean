import ACSP.ReturnCurveCharacter

/-! # The kernel of the sum of the return classes is exactly the kernel of the dual map -/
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
set_option maxHeartbeats 1600000

attribute [local instance] PicardProducts.c PicardProducts.a
open OddCohomology
variable (back : J → (Z ⟶ E)) (T : PicardProducts E)
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))

    (S : PicardProducts Z)
    (formula : curveValues u (fun x => R.rep (O.delta x)))
variable [DecidableEq J] [Nonempty J]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
local notation "L" => curveSum P O back T

variable (et : oddEtale Z)

include coord S formula et in
theorem curveSum_kernel (y : J → Points k) : (L) y = 0 ↔ q.dualMap y = 0 := by
  have := SquareZero.comm_of_points v
  have h := q.stable_curveSum v P O back T coord S formula
  constructor
  · intro e
    apply q.separates
    intro w z
    have a := h w z y
    have b := h w z 0
    rw [e] at a
    rw [map_zero,map_zero,map_zero] at b
    obtain ⟨j,h1,h2⟩ := (a.and b).exists
    exact Additive.toMul.injective (h1.unique h2)
  intro e
  obtain ⟨m,odd,kill⟩ := power_odd y
  let j : OddIndex := ⟨m,odd⟩
  have trivial : (L) y ∈ P.killedClasses j := by
    change P.pullClass P ((𝟙 Z)^m).left ((L) y) = 0
    rw [q.curveSum_power v P O back T coord,kill,map_zero]
  apply q.stable_trivial v P et j ⟨_,trivial⟩
  intro w z
  have a := h w z y
  rw [e,map_zero] at a
  exact a

include coord S formula et in
theorem curve_embedding :
    ∃ f : q.Dual →+ A, Function.Injective f ∧
      ∀ y, f (q.dualMap y) = (L) y := by
  have h := q.curveSum_kernel v P O back T coord S formula et
  have le : q.dualReturn.ker ≤ (L).ker := fun y hy =>
    (h y).mpr ((QuotientAddGroup.eq_zero_iff (N := q.dualReturn.ker) y).mpr hy)
  let f : q.Dual →+ A := QuotientAddGroup.lift _ (L) le
  refine ⟨f,(injective_iff_map_eq_zero _).mpr ?_,fun y => rfl⟩
  intro x hx
  obtain ⟨y,rfl⟩ := q.dual_onto x
  exact (h y).mp hx

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
