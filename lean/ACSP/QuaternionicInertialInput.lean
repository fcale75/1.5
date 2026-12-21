import ACSP.SplitJacquetInertia
import ACSP.QuaternionicSatake

/-! # Theorem B using inertial traces at the split degree-one primes -/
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

def ParityInertialInput (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ ι : PadicAlgCl 2 ≃+* ℂ,
    AtOdd.SplitAttachment J d ι ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.ComparisonAboveTwo J
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction ι (AtOdd.LocalLattices v)) ∧
    (∀ dv : B.divisionAt v, AtOdd.ComparisonAboveTwo J
      (DivisionReduction.atReduction J dv two) AtOdd.reduction ι TwoLines.Period.steinberg)

theorem ParityInertialInput.satake {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (h : ParityInertialInput d J v two) : ParitySatake d J v two := by
  obtain ⟨ι,odd,split,div⟩ := h
  exact ⟨odd.conductors J d ι,ι,odd.series J d ι,split,div⟩

end FiniteIsometries
end
end ACSP.Arithmetic

namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

open Module


open LocalGroups

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical

local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)
variable [IsTotallyReal F]

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_jacquet_at_two
    {v : Balls.Place F} {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (wrong : ¬ (B.divisionAt v ↔ Odd (localDegree v)))
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ (Units.mk0 a sig.nonzero))
    (surface : ball.compared spectral.spectrum)
    (forms : ParityInertialInput (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  exact quaternionic_satake_at_two sig dim hd wrong ambient plane binary spectral ball
    surface forms.satake mp

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_inertia_ball
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ (Units.mk0 a sig.nonzero))
    (surface : ball.compared spectral.spectrum)
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B, WildTransfer r (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityInertialInput (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    exact quaternionic_jacquet_at_two sig dim hd wrong ambient plane (binary away)
      spectral ball surface (other away v two wrong) mp
  obtain ⟨r,forms⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  exact odd_wild sig dim hd r ambient plane mp spectral.spectrum
    (ball.surface surface).infinite forms

end
end ACSP.Arithmetic
