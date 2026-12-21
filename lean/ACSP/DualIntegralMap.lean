import ACSP.DualTraceMap
import ACSP.DualThetaPairing

/-! # Integral multiples of the trace form with no nonzero geometric kernel points -/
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

open Hermitian.QuaternionModel
variable {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "Oᵥ" => ringAt v
local notation "dᵥ" => localDiagonal d (algebraMap F (FieldAt v))
local notation "βᵥ" => Units.val (OddPlace.idele F (Subtype.val v))
local notation "Pᵥ" => ℚ_[OddPlace.p v]
namespace PrimeTate
variable (b : Basis J ℚ F) (ha : B.a = -1) (hb : B.b = -1)
    (T : CurveTates w) (basis : OddPlace.IntegerBasis b) (bound : TorsionBound k)
local notation "Cᵥ" => Nonempty.some (fits ha hb v (T (OddPlace.p v) (OddPlace.odd v)))
local notation "B₀" => PlaneTate.power (transport ha hb T basis bound) d
variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] [Module k Z] [IsAlgClosed k]

variable {H Y V : Type} [AddCommGroup H] [AddCommGroup Y] [AddCommGroup V]
    (A : DualMaps F I k X Y H V)
variable (q : TateQuotient (PlaneTate.power (transport ha hb T basis bound) d) X)


/-- An integral representative of an arbitrary nonzero multiple of z. -/
structure Representative (z : V) where
  n : ℕ
  nz : n ≠ 0
  f : H
  matrix : A.matrix f = n • z
  trace : OnPower d b ha hb T basis bound A q n f

/-- An integral representative after all odd factors have been cancelled. -/
structure Integral {P : TatePower F I k (I × J)} (q : TateQuotient P X) (z : V) where
  e : ℕ
  f : H
  unit : ∀ v : OddPlace F, (ringAt v)ˣ
  matrix : A.matrix f = (2^e : ℕ) • z
  pairing : A.OnLattices q unit (2^e) f

variable {d b ha hb T basis bound A q} {z : V}

theorem Representative.exists_integral [IsAddTorsionFree V]
    (r : Representative d b ha hb T basis bound A q z) :
    Nonempty (Integral A q z) := by
  obtain ⟨u,h⟩ := on_lattices d b ha hb T basis bound A q r.trace
  obtain ⟨e,f,hm,hf⟩ := DualMaps.clear_odd r.nz r.matrix h
  exact ⟨e,f,u,hm,hf⟩

def Representative.integral [IsAddTorsionFree V]
    (r : Representative d b ha hb T basis bound A q z) : Integral A q z :=
  r.exists_integral.some

variable {P : TatePower F I k (I × J)} {q' : TateQuotient P X}

omit [Fintype J] [DecidableEq J] in
theorem Integral.eight (s : Integral A q' z) :
    A.OnLattices q' s.unit (2^(s.e+3)) (8 • s.f) := by
  rw [pow_add,mul_comm]
  exact s.pairing.multiple 8

omit [DecidableEq J] in
theorem Integral.kernel [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (s : Integral A q' z) (x : X) (hx : A.ev (8 • s.f) x = 0) : x = 0 :=
  s.eight.injective (hx.trans (map_zero _).symm)

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit
