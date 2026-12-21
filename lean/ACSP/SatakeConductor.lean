import ACSP.CompactSphericalVector

/-! # A conductor comparison at one split place suffices

At a second place with a spherical vector, unramifiedness follows
from the normalized Satake polynomial. -/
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
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

open LocalInertia


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

variable (ι : K₂ ≃+* ℂ) {K : Type} [NormedField K] (w : Split Z.norms K)

def SatakeConductor : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (τ : L.H →* X ≃ₗ[K₂] X)
    (inf : ¬ FiniteDimensional K₂ X) (M : Realization J.points.diagonal.range τ ι),
    Smooth τ → Admissible τ → ∀ ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤,
    ∀ {Y : Type} [AddCommGroup Y] [Module K₂ Y] [Nontrivial Y] (δ : GL (Fin 2) K →* Y ≃ₗ[K₂] Y),
      Smooth δ → Admissible δ → (∀ W, Stable δ W → W ≠ ⊥ → W = ⊤) →
      IsTensorFactor w.factor τ δ →
      ∃ ρ, SatakeAttachment Z.norms w.v (realizedComplex J M ir inf) ι ρ ∧
        ∃ a, ArtinAt w.v ρ a ∧ newvectorConductor δ a

theorem SatakeConductor.newvector (hd : B.definite) (law : B.NormTheorem)
    {t : ℕ} [Fact t.Prime] (s : Split Z.norms ℚ_[t])
    (std : Nonempty (Standard L s.v (Z.norms.n s.v)))
    (ne : s.v ≠ w.v) (odd : AwayFromTwo s.v)
    (h : SatakeConductor J ι w) : SplitNewvectorGalois J ι s w := by
  intro X _ _ τ inf M sm ad ir sph Y _ _ _ δ sn adm irr fac
  obtain ⟨ρ,sat,cond⟩ := h τ inf M sm ad ir δ sn adm irr fac
  obtain ⟨x,nx,fix⟩ := sph
  have sp := s.translate_integral τ x nx fix
  have cmp := SatakeAttachment.realized J M sm ad ir inf hd law sat
  exact ⟨ρ,sat.1,(SphericalComparison.polynomial sm ad ir ne odd std sp
    (cmp s.v ne odd)).1,fun v _ => cmp v,cond⟩

end
end ACSP.LocalGroups
