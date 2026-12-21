import ACSP.LocalSwanComparison
import ACSP.QuaternionicAbelianInversion

/-! # The local conductor inputs to Theorem B in characteristic two -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (P : Points B N)
local notation "G" => P.diagonal.range


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}


variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

def ModTwoOnFactors (e : K₂ ≃+* ℂ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → ∀ J : Realization (G) σ e,
    Smooth σ → Admissible σ → (∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤) →
    ∀ χ : FiniteCharacter J P.scalar, (∀ u : Fˣ, χ.χ ((data F).δ u) = 1) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      2 < Module.finrank K₂ E → IsTensorFactor r.factor σ τ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ v : Pl, v ≠ r.v → AwayFromTwo v → SphericalComparison N σ ρ v) ∧
        ∀ (d : Dˣ), LastUnit τ d → ∀ n : ℕ, 0 < n →
          Valued.v (C.nrd (d.val-1)) = WithZero.exp (-(n : ℤ)) → ModTwoConductor r.v ρ (2+n)


theorem modTwoOnFactors_iff (e : K₂ ≃+* ℂ) (odd : (2 : 𝓞 F) ∉ r.v.asIdeal) :
    ModTwoOnFactors P C e ↔ ResidualOnFactors P C e := by
  constructor
  · intro h X add mod σ inf J sm ad irr χ rat E addE modE fd τ sn ir large factor
    obtain ⟨ρ,ct,good,cond⟩ := h σ inf J sm ad irr χ rat τ sn ir large factor
    exact ⟨ρ,ct,good,fun d last n pos val =>
      (residual_iff_modTwo ct odd).mpr (cond d last n pos val)⟩
  intro h X add mod σ inf J sm ad irr χ rat E addE modE fd τ sn ir large factor
  obtain ⟨ρ,ct,good,cond⟩ := h σ inf J sm ad irr χ rat τ sn ir large factor
  exact ⟨ρ,ct,good,fun d last n pos val =>
    (residual_iff_modTwo ct odd).mp (cond d last n pos val)⟩

end
end ACSP.LocalGroups

namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Weil Picard Arithmetic
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {Z : LocalNorms (F := F) L}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (J : LocalAlgebras B Z)
    (e : PadicAlgCl 2 ≃+* ℂ)
local notation "K₂" => PadicAlgCl 2
local notation "Rec" => QuadraticForms.quadraticReciprocity F
local notation "Δ" => J.points.diagonal.range
local notation "N" => Z.norms
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
open Sp.Line OddDivision QuadraticForms ClassSet.Neighbor Arithmetic.FiniteIsometries
variable {t : ℕ} [Fact t.Prime] (s : Split Z.norms ℚ_[t])
    {K : Type} [NormedField K] (r : Split Z.norms K)

local notation "nrZ" => J.points.scalar.comp Z.norms.ν

def SplitModTwoGalois : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → ∀ _ : Realization (Δ) σ e,
    Smooth σ → Admissible σ → (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    (∃ x : X, x ≠ 0 ∧ ∀ g, integralGL (PadicInt.subring t) g → σ (s.factor.incl g) x = x) →
    ∀ {Y : Type} [AddCommGroup Y] [Module K₂ Y] [Nontrivial Y] (τ : GL (Fin 2) K →* Y ≃ₗ[K₂] Y),
      Smooth τ → Admissible τ → (∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) →
      IsTensorFactor r.factor σ τ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧ (Rec).inertia s.v ≤ ρ.ker ∧
        (∀ v, v ≠ s.v → v ≠ r.v → AwayFromTwo v → SphericalComparison (N) σ ρ v) ∧
        ∃ a, ModTwoConductor r.v ρ a ∧ newvectorConductor τ a


theorem splitModTwoGalois_iff (odd : (2 : 𝓞 F) ∉ r.v.asIdeal) :
    SplitModTwoGalois J e s r ↔ SplitResidualGalois J e s r := by
  constructor
  · intro h X add mod σ inf M sm ad irr sph Y addY modY nt τ sn adm ir factor
    obtain ⟨ρ,ct,unr,good,a,cond,new⟩ := h σ inf M sm ad irr sph τ sn adm ir factor
    exact ⟨ρ,ct,unr,good,a,(residual_iff_modTwo ct odd).mpr cond,new⟩
  intro h X add mod σ inf M sm ad irr sph Y addY modY nt τ sn adm ir factor
  obtain ⟨ρ,ct,unr,good,a,cond,new⟩ := h σ inf M sm ad irr sph τ sn adm ir factor
  exact ⟨ρ,ct,unr,good,a,(residual_iff_modTwo ct odd).mp cond,new⟩

end
end ACSP.LocalGroups
