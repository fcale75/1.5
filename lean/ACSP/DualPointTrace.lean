import ACSP.DualCoordinateMatrix

/-! # The integral trace form on the explicit quotient and its dual on points -/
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

def pointDuality : CurvePullback d b ha hb T basis bound (q.dualMaps w) q :=
  fromDivisors d b ha hb T basis bound (q.dualMaps w) q
    q.dualCoordinate (q.entryHom w) (fun _ _ => rfl) (fun _ _ _ => rfl) (by
      intro v s n P h y
      have kill := (q.returns v s).killed n y
      apply (Pole.value_level v.odd h kill _).mpr
      exact (q.test_coordinate s P v y).trans (q.coordinate_pair v s h y))

local instance point_matrix_torsionFree : IsAddTorsionFree
    (Matrix (I × J) (I × J) Rational) := .of_module_rat _

def pointIntegral : Integral (q.dualMaps w) q (polarization b d) :=
  (pointDuality d b ha hb T basis bound q).coordinates.representative.integral

theorem pointTrace :
    ∃ (e : ℕ) (f : q.HomDual w) (u : ∀ v : OddPlace F, (ringAt v)ˣ),
      (q.dualMaps w).matrix f = (2^e : ℕ) • polarization b d ∧
      (q.dualMaps w).OnLattices q u (2^e) f ∧
      Function.Injective ((q.dualMaps w).ev (8 • f)) := by
  let z := pointIntegral d b ha hb T basis bound q
  exact ⟨z.e,z.f,z.unit,z.matrix,z.pairing,z.eight.injective⟩

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit
