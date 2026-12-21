import ACSP.ComplexFactorTransfer
import ACSP.OneComplexEuler

/-! # Complex transfer with a single normalized principal series at each good prime -/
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

variable (recD : DivisionCorrespondence r.v D)

/-- Complex global transfer for the constituents needed in the odd case. -/
def normalizedTransfer (S : Set (HeckeDataAt r.v)) : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
      2 < Module.finrank ℂ E → IsTensorFactor r.factor σ τ →
      ∃ h ∈ S, recD.corresponds τ h.localData ∧
        ∀ v : HeightOneSpectrum (𝓞 F), v ≠ r.v → AwayFromTwo v → h.oneEuler σ Z.norms v

theorem normalizedTransfer.factors {S : Set (HeckeDataAt r.v)}
    (h : normalizedTransfer (r := r) J recD S) : factorTransfer (r := r) J recD S := by
  intro W c σ ad χ lc fin rat sc E _ _ _ τ sm ir large fac
  obtain ⟨f,hf,e,hs⟩ := h W c ad χ lc fin rat sc (E := E) τ sm ir large fac
  exact ⟨f,hf,e,fun v ne odd => HeckeDataAt.oneEuler.all_choices J odd
    (restrict_simple c.stable c.simple) (hs v ne odd)⟩

end
end ACSP.LocalGroups
