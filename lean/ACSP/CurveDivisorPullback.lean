import ACSP.CurveWeilPerfect

/-! # The input from geometric duality in terms of the divisor formula -/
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


/-- The pullback of a dual point against a Tate vector is computed on E by
the divisor formula at the image of the corresponding division point.
No choice of section spaces, translation maps or pairing is required. -/
def fromDivisors (pull : I × J → Points k →+ Y) (hom : I × J → I × J → H)
    (matrix : ∀ r s, A.matrix (hom r s) = (m*m) • (Matrix.single s r 1 : Mat))
    (evaluate : ∀ r s x, A.ev (hom r s) x = pull s (q.isogeny.toPower x r))
    (compare : ∀ (v : OddPlace F) s (n : ℕ) (P : Points k), v.p^n • P = 0 →
      ∀ y : standardGroup (I := I) v, Pole.divisorValue (v.p^n) P
        (q.isogeny.toPower (q.component v (((v.p : FieldAt v)^n)⁻¹ • y.val)) s)
        (A.test v y (pull s P))) :
    CurvePullback d b ha hb T basis bound A q where
  pairing p _ odd := (T p odd).polynomialWeil odd
  pull := pull
  hom := hom
  matrix := matrix
  evaluate := evaluate
  weil := by
    intro v s x y
    obtain ⟨n,hx⟩ := (T v.p v.odd).point_killed x
    have e := compare v s n _ hx y
    rw [division_return d b ha hb T basis bound q] at e
    exact ((T v.p v.odd).polynomial_test v.odd hx _
      (return_integral d b ha hb T basis bound q v y s) _).mp e

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit
