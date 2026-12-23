import ACSP.TameParameterBound
import ACSP.WeightTwoConductors
import ACSP.HilbertJacquetLanglands

/-! # Transfer of conductors at a quaternion division place

The least j giving a vector fixed by 1 + P^(j+1) is the conductor
exponent minus two, truncated at zero. This includes the unramified
character case. See ABPS, (18)–(19), Theorem 2.2(i), Proposition 2.5
and Theorem 2.7 (23), for m = 1 and n = 2.
-/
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

open scoped Matrix
open QuadraticForms
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F

variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]

def DivisionJL.conductors (a : Conductors F) (jl : DivisionJL v D) : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) →
    ∀ π, jl τ π → IsLeast (radicalLevels τ) (a v π - 2)

def DivisionJL.onForms (forms : Set (FiniteFactors F)) (jl : DivisionJL v D) :
    DivisionJL v D :=
  fun {_} _ _ _ τ π => jl τ π ∧ ∃ family ∈ forms, family v = π

variable {forms : Set (FiniteFactors F)} {ll : Correspondence F} {a : Conductors F}
    {jl : DivisionJL v D}

theorem DivisionJL.conductors.tame (law : DivisionJL.conductors a jl)
    (cond : LocalConductors forms ll a) (odd : AwayFromTwo v) :
    TameTypes v (transferredTypes ll (DivisionJL.onForms forms jl)) := by
  rintro E _ _ _ _ τ sm ir η ⟨π,⟨loc,family,mem,rfl⟩,rfl⟩ tame
  have level := (law τ sm ir _ loc).1
  rw [Nat.sub_eq_zero_of_le ((cond family mem v odd).tame_bound tame)] at level
  obtain ⟨x,nz,fix⟩ := level
  refine ⟨x,nz,fun u hu => fix u ?_⟩
  change ‖u.val - 1‖ < 1 at hu
  refine ⟨⟨u.val - 1,by exact hu.le⟩,?_,by simp⟩
  rw [zero_add,Submodule.pow_one]
  exact hu

end
end ACSP.LocalGroups
