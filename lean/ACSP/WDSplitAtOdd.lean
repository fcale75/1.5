import ACSP.ComplexParity
import ACSP.ConstituentCharacter

/-! # Auxiliary odd places for a constituent with finite order central character -/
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
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P)
open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "Rec" => QuadraticForms.quadraticReciprocity F

open GLTwo

variable (ι : PadicAlgCl 2 ≃+* ℂ)

open LocalGroups Weil
open LocalInertia
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra

open ClassSet.Neighbor
set_option maxHeartbeats 4600000

def WDSplitAtOdd : Prop :=
  ∀ (v : Pl), (2 : 𝓞 F) ∉ v.asIdeal → ∀ s : Integral B v,
    ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent Γ₀ W),
    let π := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible π →
    ∀ ω : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant ω → (Set.range ω).Finite →
    (∀ u : Fˣ, ω ((data F).δ u) = 1) →
    (∀ u x, π (J.points.scalar u) x = (ω u).val • x) →
    ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
      (η : GL (Fin 2) (v.adicCompletion F) →* Y ≃ₗ[ℂ] Y),
      Smooth η → Admissible η → (∀ S, Stable η S → S ≠ ⊥ → S = ⊤) →
      IsTensorFactor (untwistedPlace J s).factor π η →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ w : Pl, w ≠ v → AwayFromTwo w → sphericalWD J π ι ρ w) ∧
        (∃ a, ArtinAt v ρ a ∧ newvectorConductor η a) ∧
        (degreeOne v → (∀ u y, π (J.points.scalar u) y = y) →
          ∀ χ : (Fin 2 → (v.adicCompletion F)ˣ) →* ℂˣ, IsLocallyConstant χ →
          ∀ b : Y →ₗ[ℂ] ℂ, b ≠ 0 →
            (∀ u ∈ upperOnes (Fin 2) (v.adicCompletion F), ∀ y, b (η u y) = b y) →
            (∀ t y, b (η (diagGL t) y) = (χ t).val * b y) → complexInertia ι v χ ρ)

theorem WDSplitAtOdd.complex (hd : B.definite) (law : B.NormTheorem)
    (h : WDSplitAtOdd J ι) : ComplexSplitAtOdd J ι := by
  intro v odd s W c π ad Y _ _ _ η sm adm ir fac
  obtain ⟨ω,lc,fin,rat,sc⟩ := constituent_character J hd law v W c ad
  obtain ⟨ρ,ct,sph,cond,loc⟩ := h v odd s W c ad ω lc fin rat sc η sm adm ir fac
  exact ⟨ρ,ct,fun w ne away _ sat => (sph w ne away).formula (smooth_constituent c) ad
    (restrict_simple c.stable c.simple) away sat,cond,loc⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
