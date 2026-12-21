import ACSP.DualPointIso

/-! # The trace map is an isomorphism on geometric points -/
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


variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

variable (q : TateQuotient (PlaneTate.power (transport ha hb T basis bound) d) X)

local notation "A" => TateQuotient.dualMaps q w
local notation "z" => pointIntegral d b ha hb T basis bound q

theorem trace_bijective : Function.Bijective ((A).ev (z).f) := by
  have inject : Function.Injective ((A).ev (z).f) := (z).pairing.injective
  exact ⟨inject,q.onto_dual _ inject⟩

def traceIso : X ≃+ q.Dual :=
  AddEquiv.ofBijective ((A).ev (z).f) (trace_bijective d b ha hb T basis bound q)

theorem trace_test (v : OddPlace F) (x : Vec I (FieldAt v)) (y : standardGroup v) :
    q.test v y (traceIso d b ha hb T basis bound q (q.component v x)) =
      Additive.ofMul (v.adjusted k 0 ((z).unit v)
        (.ofAdd (Sp.form y.val ((2^(z).e : ℕ) • x)))) :=
  (z).pairing.at_place v x y

theorem trace_cross (v u : OddPlace F) (ne : v ≠ u) (x : Vec I (FieldAt v)) (y : standardGroup u) :
    q.test u y (traceIso d b ha hb T basis bound q (q.component v x)) = 0 :=
  (z).pairing.away v u ne x y

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit
