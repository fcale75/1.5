import ACSP.HilbertAuxiliaryInertia
import ACSP.HilbertJacquetLanglands
import ACSP.NewvectorScalars

/-! # The odd auxiliary places in the parity argument

Compare conductor exponents and inertia on the same local GL₂
representation. None of the local hypotheses mentions a realization
on a quaternion algebra or a choice of integral splitting. -/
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

def OddSplitJL (forms : Set (FiniteFactors F)) : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∃ π ∈ forms, ∀ v : Pl, AwayFromTwo v → splitTransfer J σ (π v)

abbrev Conductors (F : Type) [Field F] [NumberField F] :=
  ∀ v : HeightOneSpectrum (𝓞 F), GLFactor v → ℕ

def NewvectorLevels (forms : Set (FiniteFactors F)) (a : Conductors F) : Prop :=
  ∀ π ∈ forms, ∀ v : Pl, AwayFromTwo v → newvectorConductor (π v).act (a v (π v))

def HilbertWithConductors (forms : Set (FiniteFactors F)) (ll : Correspondence F)
    (a : Conductors F) (ι : K₂ ≃+* ℂ) : Prop :=
  ∀ π ∈ forms, ∃ ρ : Galois F →* GL (Fin 2) K₂,
    (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    ∀ v : Pl, AwayFromTwo v →
      (ll v (π v)).matchesGalois ι ρ ∧ ArtinAt v ρ (a v (π v))

variable {J} {ll : Correspondence F} {a : Conductors F}
    {ι : K₂ ≃+* ℂ} {forms : Set (FiniteFactors F)}

set_option maxHeartbeats 4900000
theorem OddSplitJL.auxiliary (jl : OddSplitJL J forms)
    (sph : PrincipalParameter ll) (ram : PrincipalInertia ll)
    (nv : NewvectorLevels forms a) (attach : HilbertWithConductors forms ll a ι) :
    WDSplitAtOdd J ι := by
  intro v odd s W c σ adm ω lc fc rat sc Y _ _ _ η _ _ irr fac
  obtain ⟨π,mem,split⟩ := jl W c adm ω lc fc rat sc
  obtain ⟨ρ,ct,comp⟩ := attach π mem
  have good := (awayFromTwo_iff v).mpr odd
  have ir := restrict_simple c.stable c.simple
  obtain ⟨u,act⟩ := (split v good).localFactor ir s.δ fac irr
  have lev := newvectorConductor.change (e := RingEquiv.refl ℂ)
    u.toLinearMap u.bijective act (a v (π v))
  obtain ⟨compat,art⟩ := comp v good
  refine ⟨ρ,ct,fun w _ hw => (split w hw).spherical ir sph (comp w hw).1,
    ⟨_,art,lev.mpr (nv π mem v good)⟩,?_⟩
  intro degree _ χ sm b nz unip tor
  exact ram.auxiliary compat degree u act χ sm b nz unip tor

end
end ACSP.LocalGroups
