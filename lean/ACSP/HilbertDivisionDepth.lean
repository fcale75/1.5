import ACSP.HilbertLocalFactor
import ACSP.DivisionRadicalLevels

/-! # Principal units from the local depth theorem

Use the GL₂ representation corresponding to the division factor. The
Hecke normalization changes no inertia operator. A moving principal
unit gives a positive normalized level and hence a positive break. -/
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

/-- Local Jacquet–Langlands, oriented from the division algebra to GL₂. -/
abbrev DivisionJL (v : Pl) (D : Type) [NormedDivisionRing D] :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E],
    (Dˣ →* E ≃ₗ[ℂ] E) → GLFactor v → Prop

/-- The positive-level part of ABPS, equations (18)--(19), Proposition 2.5
and Theorem 2.9, with the degree of the division algebra equal to two. -/
def DivisionJL.depth [IsUltrametricDist D] (ll : Correspondence F) (jl : DivisionJL v D) : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) →
    ∀ π, jl τ π → ∀ j : ℕ, 0 < j → IsLeast (radicalLevels τ) j →
      WildUpperBreak ((ll v π).inertial.comp (Subgroup.inclusion wild_inertia)) ((j:ℚ)/2)

def transferredTypes (ll : Correspondence F) (jl : DivisionJL v D) : DivisionTypes v D :=
  fun {_} _ _ _ τ η => ∃ π : GLFactor v, jl τ π ∧ (ll v π).inertial = η

variable [IsUltrametricDist D] [ProperSpace D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D)
    {ll : Correspondence F} {jl : DivisionJL v D}

set_option maxHeartbeats 1700000
theorem DivisionJL.depth.tame (norm : ∀ x, ‖x‖ = C.absolute x) (law : DivisionJL.depth ll jl) :
    TameTypes v (transferredTypes ll jl) := by
  rintro E _ _ _ _ τ sm ir η ⟨π,loc,rfl⟩ tame
  obtain ⟨x,nx⟩ := exists_ne (0:E)
  refine ⟨x,nx,fun u hu => ?_⟩
  suffices τ u = 1 by rw [this]; rfl
  by_contra move
  obtain ⟨d,last⟩ := last_unit sm ⟨u,hu,move⟩
  obtain ⟨n,pos,val⟩ := last_exponent C norm last
  have least := last_depth C norm ir last val
  obtain ⟨j,min,eq⟩ := (normalized_level_iff C norm τ _).mp least
  have jp : 0 < j := by
    have : (n:ℚ) = j := by linarith
    have nj : n = j := by exact_mod_cast this
    exact nj ▸ pos
  obtain ⟨w,bad⟩ := (law τ sm ir π loc j jp min).detect
  apply bad
  rw [MonoidHom.comp_apply,tame,Units.val_one,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat]

end
end ACSP.LocalGroups
