import ACSP.ArithmeticAttachments
import ACSP.OddPlaneCharacters

/-! # One reciprocity law for all the quaternionic subplanes -/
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



structure AlbertPlaneForms (r : RamifiedPrime B) (norm : B.NormTheorem)
    (C : FiniteIdeles.FrobeniusPlaces F) (cft : FiniteIdeles.ClassFieldTheory C) : Prop where
  higher : ∀ v, CentralAway δ v
  surfaces : PlaneVanishing B.a σ
  attachments : PlaneCoordinates.OddAttachments r.model
    (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
    ((S).actions s) ((S).plane_standard s) C cft

variable {d σ}

theorem AlbertPlaneForms.plane {r : RamifiedPrime B} {norm : B.NormTheorem}
    {C : FiniteIdeles.FrobeniusPlaces F} {cft : FiniteIdeles.ClassFieldTheory C}
    (h : AlbertPlaneForms d σ r norm C cft) (ar : C.arithmetic) (hd : B.definite) :
    OddPlaneInput d σ r norm :=
  ⟨h.higher,h.surfaces,_,(h.attachments.parameters ar hd norm).forms hd norm⟩

end
end ACSP.Arithmetic
