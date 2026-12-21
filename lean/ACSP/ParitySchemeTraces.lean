import ACSP.ParityTraceComparison

/-! # Comparison above two using one residual model or a Steinberg lift identified by traces -/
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


open LocalGroups

def ParitySchemeTraces (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ ι : PadicAlgCl 2 ≃+* ℂ,
    AtOdd.SplitAttachment J d ι ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.FiniteAtTwo J
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction ι) ∧
    (∀ dv : B.divisionAt v, AtOdd.SatakeAtTwo J
      (DivisionReduction.atReduction J dv two) AtOdd.reduction ι TwoLines.Period.steinberg)

set_option maxHeartbeats 1600000 in
theorem ParitySchemeTraces.models {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (hd : B.definite) (law : B.NormTheorem) (h : ParitySchemeTraces d J v two) :
    ParityOneModelComparison d J v two := by
  obtain ⟨ι,odd,split,div⟩ := h
  obtain ⟨b,hb⟩ := (odd.conductors J d ι).eventual hd law
  refine ⟨b,fun A gt => ⟨hb A gt,?_,?_⟩⟩
  · intro ns
    exact AtOdd.FiniteAtTwo.residual J d _ _ _ ι hd law
      (AtOdd.eligible_cofinite d A) ns odd (split ns)
  intro dv
  have loc := AtOdd.SatakeAtTwo.level J d (eligible d A) _ _ ι hd law odd (div dv)
  have st := AtOdd.LocalComparison.division J d _ _ ι hd law
    (AtOdd.eligible_cofinite d A) dv two loc
  exact AtOdd.DivisionPeriodInput.generic _ _ _ _ (AtOdd.DivisionSteinbergInput.periods _ _ _ _ st)

end FiniteIsometries
end
end ACSP.Arithmetic
