import ACSP.RadicalFactorExponent
import ACSP.ArtinLastBreak

/-! # The local comparison needed from Jacquet–Langlands and local Langlands

Only compare the ratio of the two local constants. There is no
assumption on depth, on the location of the last break, or on the
existence of the functional equation on the division algebra. -/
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
local notation "qᵥ" => Units.mk0 (v.asIdeal.absNorm : ℂ)
  (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))
local notation "two" => Units.mk0 (2 : ℂ) two_ne_zero

/-- At nontrivial principal-unit type the Euler factors are trivial.
The multiplier on changing the unramified variable from 1 to 2 is
2 raised to the Artin exponent of the parameter. -/
def DivisionJL.epsilon (ll : Correspondence F) (jl : DivisionJL v D) : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) →
    (∃ u ∈ principalUnits D, τ u ≠ 1) → ∀ π, jl τ π →
    ∀ ψ : v.adicCompletion F →+ Additive ℂˣ,
      PrimitiveLocal (F := F) (v := v) (k := ℂ) ψ →
      ∀ α β : ℂˣ, LocalEquation C ψ τ qᵥ 1 α → LocalEquation C ψ τ qᵥ two β →
        ∃ a, (ll v π).artin a ∧ β = α * two ^ a

variable [ProperSpace D] {ll : Correspondence F} {jl : DivisionJL v D}
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    {τ : Dˣ →* E ≃ₗ[ℂ] E} {j : ℕ} {π : GLFactor v}

set_option maxHeartbeats 1400000 in
theorem DivisionJL.epsilon.artin (norm : ∀ x, ‖x‖ = C.absolute x) (odd : AwayFromTwo v)
    (cmp : DivisionJL.epsilon C ll jl)
    (sm : Smooth τ) (ir : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    (loc : jl τ π) (pos : 0 < j) (least : IsLeast (radicalLevels τ) j) :
    (ll v π).artin (2+j) := by
  obtain ⟨ψ,hp⟩ := primitive_local (F := F) (v := v) (k := ℂ)
  obtain ⟨c,eq⟩ := radical_factor C norm odd sm ir pos least hp qᵥ
  have one := eq 1
  rw [one_pow,mul_one] at one
  obtain ⟨a,art,ratio⟩ := cmp τ sm ir (positive_level_moves pos least) π loc ψ hp _ _ one (eq two)
  have same := congrArg Units.val (mul_left_cancel ratio)
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,Units.val_mk0] at same
  have nat : (2:ℕ)^(2+j) = 2^a := by exact_mod_cast same
  rwa [Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) nat]

end
end ACSP.LocalGroups
