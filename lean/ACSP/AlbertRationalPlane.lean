import ACSP.AlbertPlaneForms
import ACSP.PositiveRationalNorm

/-! # Arithmetic inputs for the rational quaternionic planes in the Albert group -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Kernel Cayley.Double
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fˣ} {σ : F →+* ℝ}

local notation "N" => FiniteIsometries.groups B (rowWeights d)
local notation "S" => FiniteIsometries.factors B (rowWeights d)
local notation "s" => FiniteIsometries.standard B (rowWeights d)
local notation "δ" => FiniteIsometries.diagonal B (rowWeights d)
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable [IsTotallyReal F] (d σ)

variable [Subsingleton (F →+* ℝ)] (ch : (Counting.byNorm F).Chebotarev FiniteIdeles.frobeniusAt)
local notation "recip" => FiniteIdeles.RationalPlace.reciprocity (FiniteIdeles.primes ch)
  (FiniteIdeles.primes_arithmetic ch)

structure RationalPlaneForms (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  higher : ∀ v, CentralAway δ v
  ball : Picard.BallVanishing B.a
  attachments : PlaneCoordinates.OddAttachments r.model
    (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
    ((S).actions s) ((S).plane_standard s) (FiniteIdeles.primes ch) recip

variable {d σ ch}

theorem RationalPlaneForms.plane {r : RamifiedPrime B} {norm : B.NormTheorem}
    (h : RationalPlaneForms d ch r norm) :
    AlbertPlaneForms d σ r norm (FiniteIdeles.primes ch) recip :=
  ⟨h.higher,Or.inr ⟨inferInstance,h.ball⟩,h.attachments⟩

end
end ACSP.Arithmetic
