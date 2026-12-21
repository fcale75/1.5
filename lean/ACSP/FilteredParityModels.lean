import ACSP.HilbertFilteredTransfer

/-! # The parity comparison using full faithfulness on filtered modules -/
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
namespace AtOdd
variable (J : LocalAlgebras B P) (ι : PadicAlgCl 2 ≃+* ℂ)
    (two : (2 : 𝓞 F) ∈ r.asIdeal)

set_option maxHeartbeats 3400000
theorem normCharacterTwo.filtered (hd : B.definite) (law : B.NormTheorem)
    (dv : B.divisionAt r)
    (input : ComplexAtPlace J ι (ContinuousMulEquiv.refl (L.G r))
      (normCharacterTwo (P := P) r) NonzeroMonodromy) :
    GeometricAtTwo J (DivisionReduction.atReduction J dv two) ι NonzeroMonodromy := by
  refine ComplexAtPlace.geometric J _ ι _ _ _ hd law input ?_
  intro X Y _ _ _ _ τ x _ norm δ ir y ny act
  obtain ⟨χ,units,sq,h⟩ := norm dv
  exact normCharacterTwo.of_line ι δ ir y ny χ units sq (fun g => act g _ (h g))

end AtOdd

open AtOdd
set_option maxHeartbeats 5600000
theorem filtered_models (d : Fin 3 → Fˣ) (two : (2 : 𝓞 F) ∈ v.asIdeal)
    (hd : B.definite) (law : B.NormTheorem) (h : parityFiltered J v) :
    ParityOneModelComparison d J v two := by
  obtain ⟨ι,odd,split,div⟩ := h
  have oddComplex := odd.complex J ι hd law
  have aux := (oddComplex.geometric J d ι hd law).arithmetic J d ι
  obtain ⟨b,hb⟩ := (aux.conductors J d ι).eventual hd law
  refine ⟨b,fun A gt => ⟨hb A gt,?_,?_⟩⟩
  · intro ns
    have loc₀ : GeometricAtTwo J (SplitReduction.atReduction J
        (SplitReduction.splitting ns).choose (SplitReduction.splitting ns).choose_spec two)
        ι (fun ρ => LocalLattices v (LocalInertia.dualTwo.comp ρ)) :=
      sphericalTwo.geometric J ι two hd law _
      (SplitReduction.splitting ns).choose_spec
      (WDAtPlace.complex J ι _ _ _ (split _ (SplitReduction.splitting ns).choose_spec))
    have loc := SatakeAtTwo.level J d (eligible d A) _ AtOdd.reduction ι hd law aux
      (GeometricAtTwo.split J _ _ ι loc₀)
    exact SplitTateSchemeInput.residual _ _ _ _ _
      (LocalComparison.split J d _ _ _ ι hd law (eligible_cofinite d A) ns loc)
  intro dv
  have loc₀ : GeometricAtTwo J (DivisionReduction.atReduction J dv two) ι NonzeroMonodromy :=
    normCharacterTwo.filtered J ι two hd law dv
    (WDAtPlace.complex J ι _ _ _ (div dv))
  have loc := SatakeAtTwo.level J d (eligible d A) _ AtOdd.reduction ι hd law aux
    (GeometricAtTwo.traces J _ _ ι (arith := NonzeroMonodromy)
      (fun _ (h : NonzeroMonodromy _) => h.dual) loc₀)
  exact LocalComparison.monodromy J d _ _ ι hd law (eligible_cofinite d A) dv two loc

end FiniteIsometries
end
end ACSP.Arithmetic
