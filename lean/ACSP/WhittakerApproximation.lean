import ACSP.CompactCharacterTest
import ACSP.WhittakerSeparation

/-! # Passage from compact character tests to Whittaker uniqueness -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NontriviallyNormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Weil Topology Filter
open Frequency Multiplicative Gelfand
variable {ψ : P →+ Additive ℂˣ}


def approximation (ψ : P →+ Additive ℂˣ) : Prop :=
  ∀ W ∈ 𝓝 (1 : G), ∃ (U : Subgroup (G)) (θ : U →* ℂˣ) (d : G),
    IsCompact (U : Set (G)) ∧ IsOpen (U : Set (G)) ∧ IsLocallyConstant θ ∧
    Nonempty (Reversal U.subtype θ) ∧
    ∀ u : U, ∃ (a : P) (k : G), k ∈ W ∧ d * u.val * d⁻¹ = upper a * k ∧
      (ψ a).toMul = θ u

variable [TotallyDisconnectedSpace (GL (Fin 2) P)]

theorem approximation.unique (h : approximation ψ) (sm : Smooth τ) (adm : Admissible τ)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) : multiplicityOne τ ψ := by
  intro L hl nz T ht
  obtain ⟨x,hx⟩ : ∃ x, L x ≠ 0 := by
    by_contra! z
    exact nz (LinearMap.ext z)
  refine ⟨T x / L x,?_⟩
  ext y
  change T y = T x / L x * L y
  let W := {g : G | τ g x = x ∧ τ g y = y}
  have near : W ∈ 𝓝 (1 : G) := by
    filter_upwards [(sm x).eventually_eq 1,(sm y).eventually_eq 1] with g a b
    exact ⟨a.trans (by simp),b.trans (by simp)⟩
  obtain ⟨U,θ,d,cp,op,lc,⟨R⟩,fact⟩ := h W near
  let f (l : Y →ₗ[ℂ] ℂ) := l.comp (τ d).toLinearMap
  let t (z : Y) := τ d⁻¹ z
  have test (l : Y →ₗ[ℂ] ℂ) (hl' : whittaker τ ψ l) (z : Y)
      (hz : ∀ k ∈ W, τ k z = z) : testVector τ θ (f l) (t z) := by
    intro u
    obtain ⟨a,k,mem,e,eq⟩ := fact u
    change l (τ d (τ u.val (τ d⁻¹ z))) = (θ u : ℂ) * l (τ d (τ d⁻¹ z))
    simp only [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rw [← mul_assoc,e,map_mul,LinearEquiv.mul_apply,hz k mem,hl',eq]
    rfl
  have det := Gelfand.determinant sm adm ir cp op lc R
    (test L hl x (fun _ m => m.1)) (test L hl y (fun _ m => m.2))
    (test T ht x (fun _ m => m.1)) (test T ht y (fun _ m => m.2))
  have cancel (l : Y →ₗ[ℂ] ℂ) (z : Y) : f l (t z) = l z := by
    change l (τ d (τ d⁻¹ z)) = l z
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  simp only [cancel] at det
  rw [div_mul_eq_mul_div,eq_div_iff hx,mul_comm]
  exact det

end
end ACSP.ClassSet.Kirillov
