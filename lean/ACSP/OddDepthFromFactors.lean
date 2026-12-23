import ACSP.DivisionEpsilonComparison
import ACSP.TameParameterBound

/-! # Two consequences of local factor compatibility

For Theorem B we only need the tame implication. The full positive
depth formula also follows when the transferred parameter is discrete. -/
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

variable {v : HeightOneSpectrum (𝓞 F)} {D : Type} [NormedDivisionRing D]


variable [IsUltrametricDist D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D)
    [ProperSpace D] {ll : Correspondence F} {jl : DivisionJL v D}

def DivisionJL.discrete (ll : Correspondence F) (jl : DivisionJL v D) : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) →
    ∀ π, jl τ π → (ll v π).intertwines ∧ (ll v π).indecomposable

set_option maxHeartbeats 1800000

theorem DivisionJL.epsilon.depth (norm : ∀ x, ‖x‖ = C.absolute x) (odd : AwayFromTwo v)
    (cmp : DivisionJL.epsilon C ll jl) (disc : DivisionJL.discrete ll jl) :
    DivisionJL.depth ll jl := by
  intro E _ _ _ _ τ sm ir π loc j pos least
  obtain ⟨law,irr⟩ := disc τ sm ir π loc
  exact (DivisionJL.epsilon.artin C norm odd cmp sm ir loc pos least).lastBreak pos law irr

theorem DivisionJL.epsilon.tame (norm : ∀ x, ‖x‖ = C.absolute x) (odd : AwayFromTwo v)
    (cmp : DivisionJL.epsilon C ll jl) : TameTypes v (transferredTypes ll jl) := by
  rintro E _ _ _ _ τ sm ir η ⟨π,loc,rfl⟩ tame
  obtain ⟨x,nx⟩ := exists_ne (0:E)
  refine ⟨x,nx,fun u hu => ?_⟩
  suffices τ u = 1 by rw [this]; rfl
  by_contra move
  obtain ⟨d,last⟩ := last_unit sm ⟨u,hu,move⟩
  obtain ⟨n,pos,val⟩ := last_exponent C norm last
  obtain ⟨j,least,eq⟩ := (normalized_level_iff C norm τ _).mp (last_depth C norm ir last val)
  have nj : n = j := by exact_mod_cast (show (n:ℚ) = j by linarith)
  subst n
  have bound := (DivisionJL.epsilon.artin C norm odd cmp sm ir loc pos least).tame_bound tame
  omega

end
end ACSP.LocalGroups
