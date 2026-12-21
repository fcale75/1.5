import ACSP.SatakeDegreeOne

/-! # Separating Galois attachment from the comparison at one bad place

The first assertion refers to no division factor. The second may use
a different global representation, specified only by degree-one traces.
Together they imply compatibility for every good realization. -/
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

def GlobalSatake (p : Pl) : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
      ∃ ρ, SatakeAttachment Z.norms p σ e ρ

def WildTraceComparison : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
      IsTensorFactor r.factor σ τ →
      ∃ ρ, SatakeTraces Z.norms σ e ρ ∧
        ∀ w : wild (r.v.adicCompletion F), (φ τ w).val.trace =
          e (ρ ((R).decomposition r.v w.val)).val.trace

variable {J φ e} {W : Submodule ℂ (L.H → ℂ)}
    (c : ComplexConstituent J.points.diagonal.range W)
local notation "τ₀" => Shear.restrict (regular L.H ℂ) W c.stable

omit [NumberField F] in
theorem nontrivial_constituent (c : ComplexConstituent Γ W) : Nontrivial W := by
  by_contra! h
  exact c.infinite (Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] W)
    (fun x => ⟨0,Subsingleton.elim _ _⟩))

omit [NumberField F] in
theorem smooth_constituent (c : ComplexConstituent Γ W) : Smooth (Shear.restrict (regular L.H ℂ) W c.stable) := by
  let M : Occurrence Γ (Shear.restrict (regular L.H ℂ) W c.stable) :=
    ⟨W,c.stable,c.left,c.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  exact M.smooth_target

theorem WildTraceComparison.matches (h : WildTraceComparison (r := r) J φ e)
    (ad : Admissible (τ₀)) (χ : 𝔸ᶠ[F]ˣ →* ℂˣ) (sm : IsLocallyConstant χ)
    (fc : (Set.range χ).Finite) (rat : ∀ u : Fˣ, χ ((data F).δ u) = 1)
    (sc : ∀ u x, (τ₀) (J.points.scalar u) x = (χ u).val • x)
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E) (sn : Smooth τ) (ir : ∀ V, Stable τ V → V ≠ ⊥ → V = ⊤)
    (factor : IsTensorFactor r.factor (τ₀) τ)
    {ρ : Galois F →* GL (Fin 2) K₂} (good : SatakeAttachment Z.norms r.v (τ₀) e ρ)
    (w : wild (r.v.adicCompletion F)) :
    (φ τ w).val.trace = e (ρ ((R).decomposition r.v w.val)).val.trace := by
  have : Nontrivial W := nontrivial_constituent c
  obtain ⟨π,tr,eq⟩ := h W c ad χ sm fc rat sc (E := E) τ sn ir factor
  rw [eq,SatakeAttachment.trace_eq J (smooth_constituent c) ad
    (restrict_simple c.stable c.simple) good tr]

theorem WildConstituent.iff_separate [ProperSpace D] [IsUltrametricDist D] :
    WildConstituent (r := r) J φ e ↔
      GlobalSatake J e r.v ∧ WildTraceComparison (r := r) J φ e := by
  constructor
  · intro h
    constructor
    · intro W c σ ad χ sm fc rat sc
      have : Nontrivial W := nontrivial_constituent c
      obtain ⟨x,nx⟩ := exists_ne (0 : W)
      obtain ⟨E,nt,τ,sn,adm,ir,_,fac⟩ := r.exists_factor _
        (smooth_constituent c) ad (restrict_simple c.stable c.simple) nx
      have : FiniteDimensional ℂ E := division_finite sn adm ir
      obtain ⟨ρ,ct,split,_⟩ := h W c ad χ sm fc rat sc (E := ↥E) τ sn ir fac
      exact ⟨ρ,ct,split⟩
    intro W c σ ad χ sm fc rat sc E _ _ _ τ sn ir fac
    obtain ⟨ρ,ct,split,loc⟩ := h W c ad χ sm fc rat sc (E := E) τ sn ir fac
    have good : SatakeAttachment Z.norms r.v
        (Shear.restrict (regular L.H ℂ) W c.stable) e ρ := ⟨ct,split⟩
    exact ⟨ρ,good.traces,loc⟩
  rintro ⟨a,h⟩ W c σ ad χ sm fc rat sc E _ _ _ τ sn ir fac
  obtain ⟨ρ,good⟩ := a W c ad χ sm fc rat sc
  exact ⟨ρ,good.1,good.2,h.matches c ad χ sm fc rat sc τ sn ir fac good⟩

end
end ACSP.LocalGroups
