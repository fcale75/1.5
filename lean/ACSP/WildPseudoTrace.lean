import ACSP.PseudoSatakeAttachment

/-! # Local tests on wild inertia, one element at a time -/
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

variable (φ : WildParameter r.v D) (e : K₂ ≃+* ℂ)

def WildTraceTests : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
      IsTensorFactor r.factor σ τ →
      TracePrecision.PseudoTests Z.norms σ e ∧
        ∀ w : wild (r.v.adicCompletion F), TracePrecision.TestValue Z.norms σ e
          ((R).decomposition r.v w.val) (φ τ w).val.trace

theorem WildTraceComparison.tests (h : WildTraceComparison (r := r) J φ e) :
    WildTraceTests (r := r) J φ e := by
  intro W c σ ad χ lc fin rat act E _ _ _ τ sm ir fac
  obtain ⟨ρ,tr,wild⟩ := h W c ad χ lc fin rat act τ sm ir fac
  refine ⟨TracePrecision.pseudo_tests tr,fun w => ?_⟩
  rw [wild]
  exact TracePrecision.test_value tr _

theorem WildTraceTests.comparison (hd : B.definite) (law : B.NormTheorem)
    (good : SphericalTests J e r.v) (h : WildTraceTests (r := r) J φ e) :
    WildTraceComparison (r := r) J φ e := by
  intro W c σ ad χ lc fin rat act E _ _ _ τ sm ir fac
  obtain ⟨test,wild⟩ := h W c ad χ lc fin rat act τ sm ir fac
  obtain ⟨ρ,tr,val⟩ := TracePrecision.attach_pseudo J c r.v hd law ad
    (good W c ad χ lc fin rat act) test
  exact ⟨ρ,tr,fun w => (val _ _ (wild w)).symm⟩

end
end ACSP.LocalGroups
