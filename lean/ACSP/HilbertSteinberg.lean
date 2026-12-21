import ACSP.HilbertAuxiliaryTransfer

/-! # Local Jacquet–Langlands for norm characters and the transfer at the chosen place -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

open QuadraticForms
variable {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

open Arithmetic.FiniteIsometries.AtOdd

open ClassSet.Neighbor

/-- The quotient by the determinant line in unnormalized induction. -/
def GLFactor.special {r : Pl} (π : GLFactor r) : Prop :=
  ∃ χ : (r.adicCompletion F)ˣ →* ℂˣ, (∀ u ∈ localUnits r, χ u = 1) ∧
    let ξ : (Fin 2 → (r.adicCompletion F)ˣ) →* ℂˣ := χ.comp {
      toFun t := t 0 * t 1
      map_one' := one_mul _
      map_mul' := fun _ _ => mul_mul_mul_comm _ _ _ _ }
    let U := upperOnes (Fin 2) (r.adicCompletion F)
    ∃ f : Picard.Principal.space U diagGL ξ →ₗ[ℂ] π.V, Function.Surjective f ∧
      (∀ g x, f (Picard.Principal.series U diagGL ξ g x) = π.act g (f x)) ∧
      ∀ x, f x = 0 ↔ ∃ c : ℂ, ∀ g, x.val g = (χ (GeneralLinearGroup.det g)).val * c

abbrev ParityDivisionJL (L : LocalGroups (HeightOneSpectrum (𝓞 F))) (r : Pl) :=
  ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y], (L.G r →* Y ≃ₗ[ℂ] Y) → GLFactor r → Prop

def NormToSpecial (Z : LocalNorms (F := F) L) (r : Pl) (jl : ParityDivisionJL L r) : Prop :=
  ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] (η : L.G r →* Y ≃ₗ[ℂ] Y) (π : GLFactor r),
    jl η π → normCharacterTwo (P := Z) r η → π.special

def ParityJL (r : Pl) (forms : Set (FiniteFactors F)) (jl : ParityDivisionJL L r) : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∃ π ∈ forms, (∀ v : Pl, AwayFromTwo v → splitTransfer J σ (π v)) ∧
      splitTransfer J σ (π r) ∧
      (B.divisionAt r → ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
        (η : L.G r →* Y ≃ₗ[ℂ] Y), Smooth η → Admissible η →
        (∀ S, Stable η S → S ≠ ⊥ → S = ⊤) →
        IsTensorFactor (Place.factor (L := L) ⟨r,ContinuousMulEquiv.refl (L.G r)⟩) σ η →
        jl η (π r))

variable {J} {r : HeightOneSpectrum (𝓞 F)} {forms : Set (FiniteFactors F)}
    {jl : ParityDivisionJL L r}

set_option maxHeartbeats 3600000
theorem ParityJL.odd (h : ParityJL J r forms jl) : OddSplitJL J forms := by
  intro W c σ ad ω lc fin rat sc
  obtain ⟨π,m,odd,_⟩ := h W c ad ω lc fin rat sc
  exact ⟨π,m,odd⟩

end
end ACSP.LocalGroups
