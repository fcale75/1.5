import ACSP.TameInertialType

/-! # Local input at the division place in terms of inertial types

A type may be specified up to isomorphism. The only local implication
required is that a tame type has a principal-unit fixed vector. -/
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

abbrev DivisionTypes (v : Pl) (D : Type) [NormedDivisionRing D] :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E],
    (Dˣ →* E ≃ₗ[ℂ] E) → (inertia (v.adicCompletion F) →* GL (Fin 2) ℂ) → Prop

def TameTypes (v : Pl) (T : DivisionTypes v D) : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
    ∀ η, T τ η → (∀ w : wild (v.adicCompletion F), η (Subgroup.inclusion wild_inertia w) = 1) →
      ∃ z : E, z ≠ 0 ∧ ∀ d ∈ principalUnits D, τ d z = z

variable (T : DivisionTypes r.v D) (e : K₂ ≃+* ℂ)

def TypeAttachment : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
      (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
      IsTensorFactor r.factor σ τ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ v : Pl, v ≠ r.v → AwayFromTwo v →
          ∀ P, NormalizedSatake Z.norms σ v P → (arithmeticPrimes F).SphericalFormula v e ρ P) ∧
        ∃ (η : inertia (r.v.adicCompletion F) →* GL (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ),
          T τ η ∧ Finite η.range ∧ InertiaFormula e ((arithmeticPrimes F).onInertia r.v ρ) η N

end
end ACSP.LocalGroups
