import ACSP.HilbertCompatibility
import ACSP.HilbertDivisionDepth

/-! # From global Jacquet–Langlands to the simultaneous local comparisons

Jacquet–Langlands involves only complex representations. The two-adic
representation is taken from the transferred family, and the same local
GL₂ factor is passed to the local depth theorem. -/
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
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}

/-- The parallel weight two case. At the split places it suffices to use
any one algebra splitting. No compatibility with a lattice is required. -/
def GlobalJL (forms : Set (FiniteFactors F)) (jl : DivisionJL r.v D) : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∃ π ∈ forms, (∀ v : Pl, v ≠ r.v → AwayFromTwo v → splitTransfer J σ (π v)) ∧
      ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (_ : FiniteDimensional ℂ Y)
        (_ : Nontrivial Y) (υ : Dˣ →* Y ≃ₗ[ℂ] Y),
        Smooth υ ∧ (∀ V, Stable υ V → V ≠ ⊥ → V = ⊤) ∧ IsTensorFactor r.factor σ υ ∧ jl υ (π r.v)

variable {J} {ll : Correspondence F} {jl : DivisionJL r.v D} {e : K₂ ≃+* ℂ}
    {forms : Set (FiniteFactors F)}

set_option maxHeartbeats 2800000
theorem GlobalJL.local_global (transfer : GlobalJL (r := r) J forms jl)
    (odd : AwayFromTwo r.v) (law : PrincipalParameter ll)
    (newton : HilbertCompatibility forms ll e) :
    LocalGlobalTypes (r := r) J (transferredTypes ll jl) e := by
  intro W c σ ad χ sm fc rat sc
  obtain ⟨π,mem,split,Y,_,_,_,_,υ,su,iu,fu,loc⟩ := transfer W c ad χ sm fc rat sc
  obtain ⟨ρ,ct,comp⟩ := newton π mem
  have irr := restrict_simple c.stable c.simple
  exact ⟨ρ,ct,fun v ne good => (split v ne good).spherical irr law (comp v good),
    Y,inferInstance,inferInstance,inferInstance,inferInstance,υ,su,iu,fu,_,_,
    ⟨π r.v,loc,rfl⟩,(ll r.v (π r.v)).finite,(comp r.v odd).inertia_eq⟩

end
end ACSP.LocalGroups
