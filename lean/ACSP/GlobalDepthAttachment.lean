import ACSP.GlobalDivisionDepth

/-! # Galois attachment using one local comparison per place -/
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

open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}

variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

/-- The local condition at r is tested on the original space of automorphic
forms. It is needed only if principal units of reduced norm one move a
vector. At spherical primes a single normalized induction is enough. -/
def GlobalDepthAttachment (e : K₂ ≃+* ℂ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → ∀ M : Realization J.points.diagonal.range σ e,
    Smooth σ → Admissible σ → (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    ∀ χ : FiniteCharacter M J.points.scalar, (∀ u : Fˣ, χ.χ ((data F).δ u) = 1) →
    (∃ d ∈ principalUnits D, r.localNorm Z.norms d = 1 ∧ σ (r.factor.incl d) ≠ 1) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ v : Pl, v ≠ r.v → AwayFromTwo v → SingleSpherical Z.norms σ ρ v) ∧
      PreservesDepth (r := r) C (σ.comp r.factor.incl) ρ

variable [IsUltrametricDist D] [ProperSpace D] {e : PadicAlgCl 2 ≃+* ℂ}

theorem GlobalDepthAttachment.on_factors (normD : ∀ x, ‖x‖ = C.absolute x)
    (forms : GlobalDepthAttachment (r := r) C J e) :
    DepthOnFactors (r := r) J.points C e := by
  intro X add mod σ inf M sm ad irr χ rat E addE modE finE τ sn ir large factor
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans (by decide : 0 < 2) large)
  have moved : ∃ d ∈ principalUnits D, r.localNorm Z.norms d = 1 ∧ σ (r.factor.incl d) ≠ 1 := by
    by_contra! no
    obtain ⟨y,ny⟩ := exists_ne (0:E)
    obtain ⟨i,p,left,act,_⟩ := factor.summand
    apply no_principal_fixed (r := r) C normD ir large Z.norms y ny
    intro d hd one
    apply left.injective
    rw [← act,no d hd one]
    rfl
  obtain ⟨ρ,ct,good,depth⟩ := forms σ inf M sm ad irr χ rat moved
  refine ⟨ρ,ct,fun v ne odd =>
    (single_spherical_iff J sm ad irr ne odd).mp (good v ne odd),depth.1,?_⟩
  intro δ pos h
  apply depth.2 δ pos
  rwa [global_depth_set C irr factor]

theorem GlobalDepthAttachment.conductor (normD : ∀ x, ‖x‖ = C.absolute x)
    (forms : GlobalDepthAttachment (r := r) C J e) :
    GaloisOnFactors (r := r) J.points C e :=
  DepthOnFactors.conductor (r := r) J.points C normD
    (GlobalDepthAttachment.on_factors (r := r) C J normD forms)

end
end ACSP.LocalGroups
