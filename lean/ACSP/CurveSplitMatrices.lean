import ACSP.CurvePrimeMatrices

/-! # The integral quaternion generators in the chosen splitting -/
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

open LineTate Hermitian.QuaternionModel
open scoped Matrix
variable (ha : B.a = -1) (hb : B.b = -1) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "Oᵥ" => ringAt v
local notation "σᵥ" => algebraMap F (FieldAt v)
namespace CurvePlane


def restrictMatrix : Hamilton.Rational →+* Two Kᵥ :=
  (splitting ha hb v).δ.toRingEquiv.toRingHom.comp
    ((B.toLocal σᵥ).comp (Hamilton.extend ha hb))

theorem matrix_relations :
    RowPair.Relations (matrix ha hb v qi) (matrix ha hb v qj) := by
  let f := restrictMatrix ha hb v
  let a := star (integerQuaternion qi)
  let b := star (integerQuaternion qj)
  have aa : a * a = -1 := by ext <;> simp [a,integerQuaternion,qi]
  have bb : b * b = -1 := by ext <;> simp [b,integerQuaternion,qj]
  have ba : b * a = -(a * b) := by ext <;> simp [a,b,integerQuaternion,qi,qj]
  change RowPair.Relations (f a) (f b)
  constructor
  · rw [← map_mul,aa,map_neg,map_one]
  · rw [← map_mul,bb,map_neg,map_one]
  · rw [← map_mul,ba,map_neg,map_mul]

theorem matrix_integral (u : ℍ[ℤ]) : RowPair.Integral (ringAt v) (matrix ha hb v u) := by
  apply ((splitting ha hb v).order _).mp
  let a := star (integerQuaternion u)
  change integralCoefficients B v.val (B.mapCoefficients σᵥ (B.equiv (Hamilton.extend ha hb a)))
  rw [Hamilton.extend_eq]
  simp [integralCoefficients,mapCoefficients,a,integerQuaternion]

theorem ring_local : IsLocalRing (ringAt v) :=
  inferInstanceAs (IsLocalRing (v.val.adicCompletionIntegers F))

attribute [local instance] ring_local

theorem two_unit : IsUnit (2 : ringAt v) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  have nz := mt (LocalHamilton.reduce_zero v.val 2).mp v.property
  rwa [map_ofNat] at nz

end CurvePlane

end
end ACSP.Arithmetic.HamiltonSplit

