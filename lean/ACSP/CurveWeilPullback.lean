import ACSP.CurveWeilCharacter

/-! # Recovering the pairings on the quotient by functoriality -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]

open Matrix HamiltonCurve CurvePlane SplitUnitary
open scoped Quaternion
variable {k : Type} [Field k] [CharP k 2] {w : Omega k}
    {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {ha : B.a = -1} {hb : B.b = -1}

open Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
variable {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ)
namespace PrimeTate
variable (b : Basis J ℚ F) (ha : B.a = -1) (hb : B.b = -1)
    (T : CurveTates w) (basis : OddPlace.IntegerBasis b) (bound : TorsionBound k)
local notation "B₀" => PlaneTate.power (transport ha hb T basis bound) d
variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] [Module k Z] [IsAlgClosed k]

local notation "Mat" => Matrix (I × J) (I × J) Rational
variable {H Y : Type} [AddCommGroup H] [AddCommGroup Y]
    (A : DualMaps F I k X Y H (Matrix (I × J) (I × J) Rational))
variable (q : TateQuotient (PlaneTate.power (transport ha hb T basis bound) d) X)

local notation "m" => TatePower.index (B₀)


omit [DecidableEq I] [IsAlgClosed k] in
include q in
theorem return_integral (v : OddPlace F) (y : standardGroup (I := I) v) (s : I × J) :
    IntegralRow (PadicInt.subring v.p) (m • columns d v b ha hb T y.val s) := by
  apply ((T v.p v.odd).kernel _).mp
  rw [← return_column q,← component_eq d v b ha hb T basis bound q y.val,
    (q.component_zero v _).mpr y.property,map_zero]
  rfl

/-- Test the pullback of a point of the dual curve against an integral
Tate vector by pairing on the original curve. -/
structure CurvePullback where
  pairing : ∀ p : ℕ, ∀ [Fact p.Prime], ∀ odd : Odd p, CurveWeil (T p odd)
  pull : I × J → Points k →+ Y
  hom : I × J → I × J → H
  matrix : ∀ r s, A.matrix (hom r s) = (m*m) • (Matrix.single s r 1 : Mat)
  evaluate : ∀ r s x, A.ev (hom r s) x = pull s (q.isogeny.toPower x r)
  weil : ∀ (v : OddPlace F) s (x : Fin 2 → ℚ_[v.p]) (y : standardGroup (I := I) v),
    A.test v y (pull s ((T v.p v.odd).point x)) =
      (pairing v.p v.odd).test _ (return_integral d b ha hb T basis bound q v y s)
        ((T v.p v.odd).point x)

namespace CurvePullback
variable {d b ha hb T basis bound A q}
    (C : CurvePullback d b ha hb T basis bound A q)

def coordinates : CoordinateDuality d b ha hb T basis bound A q where
  plane p _ odd := (C.pairing p odd).plane (by
    obtain ⟨n,h⟩ := odd
    rw [h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,CharTwo.two_eq_zero,
      zero_mul,zero_add]
    exact one_ne_zero)
  pull := C.pull
  hom := C.hom
  matrix := C.matrix
  evaluate := C.evaluate
  weil v s x y := (C.weil v s x y).trans
    ((C.pairing v.p v.odd).plane_eq (v.nonzero k) x _ _)

end CurvePullback
end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit
