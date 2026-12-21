import ACSP.DivisionParityParameters
import ACSP.SplitTorsionInput
import ACSP.QuaternionicCuspidal

/-! # Both local comparisons at a place where the invariant differs from Hamilton's -/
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

open FiniteIdeles TwoLines

local notation "Oᵣ" => r.adicCompletionIntegers F

/-- Fix a place above two. In the split case use the full two-torsion. In
the division case use special comparison only for unramified norm eigenforms. -/
def ParityLocalForms (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  let C := QuadraticForms.quadraticReciprocity F
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    twoSplitPlaces d J A ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.TorsionInput J d (eligible d A) C
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction) ∧
    (∀ dv : B.divisionAt v, AtOdd.DivisionInput J d (eligible d A) C AtOdd.reduction dv two)

theorem ParityLocalForms.parameters (τ : F →+* ℝ) (hd : B.definite) (norm : B.NormTheorem)
    {two : (2 : 𝓞 F) ∈ v.asIdeal} (wrong : ¬ (B.divisionAt v ↔ Odd (localDegree v)))
    (forms : ParityLocalForms d J v two) : SplitParameters d J := by
  obtain ⟨b,h⟩ := forms
  by_cases dv : B.divisionAt v
  · have degree : Even (localDegree v) :=
      Nat.not_odd_iff_even.mp fun odd => wrong ⟨fun _ => odd,fun _ => dv⟩
    exact SplitParameters.of_division_special τ hd norm two dv degree
      ⟨b,fun A gt => ⟨(h A gt).1,(h A gt).2.2 dv⟩⟩
  have degree : Odd (localDegree v) := by
    by_contra ne
    exact wrong ⟨fun e => False.elim (dv e),fun e => False.elim (ne e)⟩
  exact (SplitCuspidal.of_two_torsion two dv degree (J := J) (d := d)
    ⟨b,fun A gt => ⟨(h A gt).1,(h A gt).2.1 dv⟩⟩).forms τ hd norm

end FiniteIsometries
end
end ACSP.Arithmetic
