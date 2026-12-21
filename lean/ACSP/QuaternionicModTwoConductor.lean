import ACSP.ModTwoOnFactors

/-! # Theorem B using mod 2 Swan exponents at the odd conductor primes -/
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

def splitModTwoConductors (d : Fin 3 → Fˣ) (J : LocalAlgebras B P) (A : AuxiliaryPrimes B 2) : Prop :=
  ∀ l, ∀ r : eligible d A,
    ∃ e : PadicAlgCl 2 ≃+* ℂ, LocalGroups.SplitModTwoGalois J e (firstGL d J (A.v l))
      (secondGL r.property.2.1.some d J)

def ParityModTwoComparison (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    splitModTwoConductors d J A ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.SplitFactorInput J d (eligible d A)
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction) ∧
    (∀ dv : B.divisionAt v, AtOdd.DivisionFactorInput J d (eligible d A) AtOdd.reduction dv two)


theorem parityModTwo_iff {two : (2 : 𝓞 F) ∈ v.asIdeal} :
    ParityModTwoComparison d J v two ↔ ParityResidualComparison d J v two := by
  have eq (A : AuxiliaryPrimes B 2) : splitModTwoConductors d J A = splitResidualConductors d J A := by
    unfold splitModTwoConductors splitResidualConductors
    apply propext
    exact forall_congr' fun l => forall_congr' fun r => exists_congr fun e =>
      LocalGroups.splitModTwoGalois_iff J e (firstGL d J (A.v l))
      (secondGL r.property.2.1.some d J) r.property.1
  unfold ParityModTwoComparison ParityResidualComparison
  simp only [eq]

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
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries


set_option maxHeartbeats 1800000 in
theorem quaternionic_mod_two_acsp
    (nonHamilton : ¬ Hamilton F D)
    (plane : ∀ᶠ w in cofinite, FiniteAbAway ((S).diagonal s) w)
    (binary : B.splitAway → ∀ᶠ w in cofinite,
      FiniteAbAway (FiniteIsometries.diagonal B (firstTwo (sig.diagonal m ∘ Sum.inl))) w)
    (surface : Picard.FiniteHeckeSurface B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        FiniteAbAway ((S).diagonal s) r.v ∧
        LocalGroups.ModTwoOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
          (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityModTwoComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t]) (odd : t ≠ 2)
    (ambient : FiniteAbAway ((T).diagonal u) x.prime) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  refine quaternionic_abelian_acsp sig dim hd nonHamilton plane binary surface ?_
    (fun away v two wrong => parityModTwo_iff.mp (other away v two wrong)) U cp x odd ambient
  intro existsR
  obtain ⟨r,ι,div,forms⟩ := ramified existsR
  exact ⟨r,ι,div,(LocalGroups.modTwoOnFactors_iff
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) (Z₁).points r.completion.model ι r.odd).mp forms⟩

set_option maxHeartbeats 1800000 in
theorem quaternionic_mod_two_order
    (nonHamilton : ¬ Hamilton F D)
    (plane : ∀ᶠ w in cofinite, FiniteAbAway ((S).diagonal s) w)
    (binary : B.splitAway → ∀ᶠ w in cofinite,
      FiniteAbAway (FiniteIsometries.diagonal B (firstTwo (sig.diagonal m ∘ Sum.inl))) w)
    (surface : Picard.FiniteHeckeSurface B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        FiniteAbAway ((S).diagonal s) r.v ∧
        LocalGroups.ModTwoOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
          (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityModTwoComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (places : TwoSplitPlaces B (sig.diagonal m))
    (laws : QuaternionicLaws B (sig.diagonal m)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  refine quaternionic_abelian_order sig dim hd nonHamilton plane binary surface ?_
    (fun away v two wrong => parityModTwo_iff.mp (other away v two wrong)) U cp places laws
  intro existsR
  obtain ⟨r,ι,div,forms⟩ := ramified existsR
  exact ⟨r,ι,div,(LocalGroups.modTwoOnFactors_iff
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) (Z₁).points r.completion.model ι r.odd).mp forms⟩

end
end ACSP.Arithmetic
