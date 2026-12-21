import ACSP.ParityFactorForms
import ACSP.SplitFactorCuspidal

/-! # Parity at two using comparison for individual tensor factors at split places -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

def splitComparison (d : Fin 3 → Fˣ) (J : LocalAlgebras B P) (A : AuxiliaryPrimes B 2) : Prop :=
  ∀ l, ∀ r : eligible d A,
    let q := secondBall r.property.2.1.some d J r.property.1
    ∃ e : PadicAlgCl 2 ≃+* ℂ, LocalGroups.SplitFactorGalois J e (firstGL d J (A.v l))
      (secondGL r.property.2.1.some d J) q.d.O q.m

def ParityLocalComparison (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    splitComparison d J A ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.SplitFactorInput J d (eligible d A)
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction) ∧
    (∀ dv : B.divisionAt v, AtOdd.DivisionFactorInput J d (eligible d A) AtOdd.reduction dv two)

theorem ParityLocalComparison.factors {two : (2 : 𝓞 F) ∈ v.asIdeal} (hd : B.definite)
    (law : B.NormTheorem) (h : ParityLocalComparison d J v two) : ParityFactorForms d J v two := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun A large => ?_⟩
  obtain ⟨split,rest⟩ := hb A large
  refine ⟨?_,rest⟩
  intro l r
  obtain ⟨e,h⟩ := split l r
  exact LocalGroups.SplitFactorGalois.cuspidal J e _ _ _ _ hd law r.property.1 h

end FiniteIsometries
end
end ACSP.Arithmetic
