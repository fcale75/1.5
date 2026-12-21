import ACSP.SplitResidualInput

/-! # Comparison at a single place above two -/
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

def ParityOneModelComparison (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    splitNewvectors d J A ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.SplitResidualInput J d (eligible d A)
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction) ∧
    (∀ dv : B.divisionAt v, AtOdd.DivisionGenericInput J d (eligible d A) AtOdd.reduction dv two)

set_option maxHeartbeats 380000 in
theorem splitNewvectors.two_places {A : AuxiliaryPrimes B 2}
    (hd : B.definite) (law : B.NormTheorem) (split : splitNewvectors d J A) :
    twoSplitPlaces d J A := by
  intro l r
  obtain ⟨e,h⟩ := split l r
  let q := secondBall r.property.2.1.some d J r.property.1
  obtain ⟨nz,lt⟩ := ball_bound q
  apply LocalGroups.SplitFactorGalois.cuspidal J e _ _ _ _ hd law r.property.1
  exact LocalGroups.SplitNewvectorGalois.factors J e (firstGL d J (A.v l))
    (secondGL r.property.2.1.some d J) (O := q.d.O) (m := q.m)
    r.property.1 (small_below r.val) q.base.integral.bounded nz lt h

set_option maxHeartbeats 540000 in
theorem ParityOneModelComparison.parameters (τ : F →+* ℝ) (hd : B.definite) (norm : B.NormTheorem)
    {two : (2 : 𝓞 F) ∈ v.asIdeal} (wrong : ¬ (B.divisionAt v ↔ Odd (localDegree v)))
    (forms : ParityOneModelComparison d J v two) : SplitParameters d J := by
  by_cases dv : B.divisionAt v
  · have generic : ParityGenericComparison d J v two := by
      obtain ⟨b,h⟩ := forms
      exact ⟨b,fun A gt => ⟨(h A gt).1,fun ns => (ns dv).elim,(h A gt).2.2⟩⟩
    exact (generic.newvectors.localComparison.factors hd norm).trace hd norm
      |>.local_forms.parameters τ hd norm wrong
  have degree : Odd (localDegree v) := by
    by_contra ne
    exact wrong ⟨fun e => False.elim (dv e),fun e => False.elim (ne e)⟩
  apply SplitCuspidal.forms _ τ hd norm
  apply SplitCuspidal.of_split two dv degree
  obtain ⟨b,h⟩ := forms
  refine ⟨b,fun A gt => ?_⟩
  obtain ⟨split,ns,_⟩ := h A gt
  exact ⟨split.two_places hd norm, AtOdd.SplitResidualInput.cuspidal _ _ _ _ _ hd norm (ns dv)⟩

end FiniteIsometries
end
end ACSP.Arithmetic
