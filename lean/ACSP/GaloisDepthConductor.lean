import ACSP.DivisionNumericalDepth
import ACSP.UpperRamificationBreak
import ACSP.GaloisOnFactors

/-! # The conductor comparison from local irreducibility and depth preservation -/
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


open LocalInertia
variable {E : Type} [AddCommGroup E] [Module K₂ E] {τ : Dˣ →* E ≃ₗ[K₂] E}

/-- The comparison required at the odd division place for a local
factor of dimension greater than two. Only positive depths are tested. -/
def PreservesDepth (τ : Dˣ →* E ≃ₗ[K₂] E) (ρ : Galois F →* GL (Fin 2) K₂) : Prop :=
  let T := ρ.comp ((R).decomposition r.v)
  IrreducibleColumns T ∧ ∀ δ : ℚ, 0 < δ → IsLeast (depthSet C τ) δ → UpperBreak T δ

theorem PreservesDepth.artin (normD : ∀ x, ‖x‖ = C.absolute x)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (comp : PreservesDepth (r := r) C τ ρ) (d : Dˣ) (last : LastUnit τ d)
    (n : ℕ) (pos : 0 < n) (lev : Valued.v (C.nrd (d.val-1)) = WithZero.exp (-(n:ℤ))) :
    ArtinAt r.v ρ (2+n) := by
  have depth := last_depth C normD ir last lev
  have b := comp.2 _ (by positivity) depth
  obtain ⟨sw,fix⟩ := b.conductor comp.1
  refine ⟨n,sw,?_⟩
  rw [fix,finrank_bot,tsub_zero]

def DepthOnFactors (e : K₂ ≃+* ℂ) : Prop :=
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
        PreservesDepth (r := r) C τ ρ

theorem DepthOnFactors.conductor {e : PadicAlgCl 2 ≃+* ℂ}
    (normD : ∀ x, ‖x‖ = C.absolute x)
    (forms : DepthOnFactors (r := r) P C e) : GaloisOnFactors (r := r) P C e := by
  intro X add mod σ inf J sm ad irr χ rat E addE modE finE τ sn ir large factor
  obtain ⟨ρ,ct,good,depth⟩ := forms σ inf J sm ad irr χ rat τ sn ir large factor
  exact ⟨ρ,ct,good,PreservesDepth.artin (r := r) C normD ir depth⟩

end
end ACSP.LocalGroups
