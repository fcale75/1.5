import ACSP.ParityIndependentLevel
import ACSP.SatakeConductor

/-! # Galois inputs without auxiliary levels in the parity argument -/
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

def SplitConductors (d : Fin 3 → Fˣ) (J : LocalAlgebras B P) : Prop :=
  ∀ (w : Pl) (ok : regularAt B w), ∃ ι : PadicAlgCl 2 ≃+* ℂ,
    SatakeConductor J ι (secondGL ok.2.some d J)

theorem SplitConductors.eventual (hd : B.definite) (law : B.NormTheorem)
    (h : SplitConductors d J) :
    ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t → splitNewvectors d J A := by
  have good : ∀ᶠ w in cofinite, Nonempty (Standard L w (P.norms.n w)) ∧ AwayFromTwo w :=
    P.ordinary.and (FiniteIdeles.support ((data F).δ (Units.mk0 (2:F) two_ne_zero)))
  obtain ⟨b,hb⟩ := cofinite_above (B := B) good
  refine ⟨b,?_⟩
  intro A gt l w
  obtain ⟨std,odd⟩ := hb A.t gt (A.v l)
  have ok : regularAt B w.val := ⟨w.property.1,w.property.2.1⟩
  obtain ⟨ι,attach⟩ := h w.val ok
  have ne : (A.v l).prime ≠ w.val := fun e => w.property.2.2.2.2.2 ⟨l,e⟩
  exact ⟨ι,SatakeConductor.newvector J ι (secondGL ok.2.some d J) hd law
    (firstGL d J (A.v l)) std ne odd attach⟩

def ParitySatake (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  SplitConductors d J ∧ ∃ ι : PadicAlgCl 2 ≃+* ℂ,
    AtOdd.PrincipalSeriesComparison J d ι ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.ComparisonAboveTwo J
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction ι (AtOdd.LocalLattices v)) ∧
    (∀ dv : B.divisionAt v, AtOdd.ComparisonAboveTwo J
      (DivisionReduction.atReduction J dv two) AtOdd.reduction ι TwoLines.Period.steinberg)

set_option maxHeartbeats 1000000 in
theorem ParitySatake.constituents {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (hd : B.definite) (law : B.NormTheorem) (h : ParitySatake d J v two) :
    ParityConstituentComparison d J v two := by
  obtain ⟨cond,ι,aux,split,div⟩ := h
  obtain ⟨b,hb⟩ := cond.eventual hd law
  exact ⟨ι,b,fun A gt => ⟨hb A gt,
    fun ns => AtOdd.ComparisonAboveTwo.level J d _ _ _ ι hd law aux (split ns),
    fun dv => AtOdd.ComparisonAboveTwo.level J d _ _ _ ι hd law aux (div dv)⟩⟩

end FiniteIsometries
end
end ACSP.Arithmetic
