import ACSP.GlobalPositiveDepth

/-! # Only the implication from tame inertia to depth zero is needed -/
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
def TameAttachment (e : K₂ ≃+* ℂ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → ∀ M : Realization J.points.diagonal.range σ e,
    Smooth σ → Admissible σ → (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    ∀ χ : FiniteCharacter M J.points.scalar, (∀ u : Fˣ, χ.χ ((data F).δ u) = 1) →
    (∃ d ∈ principalUnits D, r.localNorm Z.norms d = 1 ∧ σ (r.factor.incl d) ≠ 1) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ v : Pl, v ≠ r.v → AwayFromTwo v → SingleSpherical Z.norms σ ρ v) ∧
      ((R).wild r.v ≤ ρ.ker → 0 ∈ depthSet C (σ.comp r.factor.incl))

variable [IsUltrametricDist D] [ProperSpace D] {e : PadicAlgCl 2 ≃+* ℂ}

open LocalInertia

theorem GlobalDepthAttachment.tame (normD : ∀ x, ‖x‖ = C.absolute x)
    (forms : GlobalDepthAttachment (r := r) C J e) :
    TameAttachment (r := r) C J e := by
  intro X add mod σ inf M sm ad irr χ rat moved
  obtain ⟨ρ,ct,good,_,depth⟩ := forms σ inf M sm ad irr χ rat moved
  refine ⟨ρ,ct,good,fun tame => ?_⟩
  obtain ⟨d,hd,_,move⟩ := moved
  obtain ⟨n,pos,least⟩ := global_positive_depth C normD r.inc sm irr hd move
  obtain ⟨E,π,b,_,_,_,_,_,_,_,⟨g,hg,ne⟩,_⟩ := depth _ (by positivity) least
  exact (ne (MonoidHom.mem_ker.mp (tame ⟨g,hg.1,rfl⟩))).elim

theorem TameAttachment.compatibility (normD : ∀ x, ‖x‖ = C.absolute x)
    (forms : TameAttachment (r := r) C J e) : TensorCompatibility J.points e r := by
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
  refine ⟨ρ,ct,fun v ne odd h sp =>
    SphericalComparison.polynomial sm ad irr ne odd h sp
      ((single_spherical_iff J sm ad irr ne odd).mp (good v ne odd)),?_⟩
  intro tame
  obtain ⟨d,hd,_,move⟩ := moved
  obtain ⟨n,pos,least⟩ := global_positive_depth C normD r.inc sm irr hd move
  have le := least.2 (depth tame)
  exact (not_le.mpr (by positivity) le).elim

end
end ACSP.LocalGroups
