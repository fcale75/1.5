import ACSP.SphericalStabilizer
import ACSP.CuspidalSatake

/-! # The local polynomial in the Galois comparison -/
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



section
variable {X : Type} [AddCommGroup X] [Module K₂ X] {σ : L.H →* X ≃ₗ[K₂] X}
    {v : HeightOneSpectrum (𝓞 F)}
    (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (ne : v ≠ p) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (N.n v)))
    (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x)

def satakePolynomial : Polynomial K₂ :=
  (unique_satake (N := N) sm ad irr ne odd h sp).exists.choose

theorem satake_iff (ρ : Galois F →* GL (Fin 2) K₂) :
    SatakeAt (N := N) h.some σ ρ ↔
      (ρ ((R).frob v)).val.charpoly = satakePolynomial (N := N) sm ad irr ne odd h sp := by
  have uniq := unique_satake (N := N) sm ad irr ne odd h sp
  change IsSatakePolynomial (N := N) h.some σ (ρ ((R).frob v)).val.charpoly ↔ _
  exact ⟨fun hp => uniq.unique hp uniq.exists.choose_spec,
    fun eq => eq.symm ▸ (show IsSatakePolynomial (N := N) h.some σ
      (satakePolynomial (N := N) sm ad irr ne odd h sp) from uniq.exists.choose_spec)⟩

end

/-- The comparison at good primes involves no global level or sums of translates. -/
def CuspidalPolynomial (r : L.Place Dˣ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → Nonempty (Occurrence (G) σ) →
    ∀ (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤),
    (∀ u, ∃ c : K₂ˣ, ∀ x, σ (P.scalar u) x = c.val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      2 < Module.finrank K₂ E → copies r.factor σ τ = ⊤ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ (v : Pl) (ne : v ≠ r.v) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (N.n v)))
          (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x),
          (R).inertia v ≤ ρ.ker ∧ (ρ ((R).frob v)).val.charpoly =
            satakePolynomial (N := N) sm ad irr ne odd h sp) ∧
        ¬ (R).wild r.v ≤ ρ.ker

theorem CuspidalPolynomial.satake (forms : CuspidalPolynomial P r) : CuspidalSatake P r := by
  intro X add mod σ inf occurs sm ad irr char E addE modE finE τ sn simple large span
  obtain ⟨ρ,ct,good,wild⟩ := forms σ inf occurs sm ad irr char τ sn simple large span
  refine ⟨ρ,ct,?_,wild⟩
  intro v ne odd h sp
  obtain ⟨ur,eq⟩ := good v ne odd h sp
  exact ⟨ur,(satake_iff (N := N) sm ad irr ne odd h sp ρ).mpr eq⟩

end
end ACSP.LocalGroups
