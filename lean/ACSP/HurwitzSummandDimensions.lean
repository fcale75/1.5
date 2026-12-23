import ACSP.HurwitzEvenCoordinates

/-!
# The three bounds before changing the field of coefficients

The even coordinate maps are taken directly on the summand,
without requiring a model for its quotient by the fixed line.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

open Weil
variable {V W Y M : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [AddCommGroup M] [Module k M]
    (τ : G →* V ≃ₗ[k] V) (υ : G →* W ≃ₗ[k] W)
    (α β : G →* Y ≃ₗ[k] Y) (ρ : G →* M ≃ₗ[k] M) (U : Submodule k M)

variable (first : Essential τ α ∨ Essential υ α) (second : Essential τ β ∨ Essential υ β)
    (sep : Separates α β ρ U) [FiniteDimensional k M]

include first second sep in
theorem plain_zero (zero : Subsingleton U) (a : Excluded τ ρ) (b : Excluded υ ρ) :
    Subsingleton M :=
  trivial_part τ ρ υ (coordinates τ υ α β ρ U first second zero sep) a b

variable [FiniteDimensional k V] [FiniteDimensional k W] [FiniteDimensional k Y]
    (fixed : ∀ g x, x ∈ U → ρ g x = x) (dim : finrank k U = 1)
    (D : EvenData τ α) (E : EvenData υ β) (one : UniqueImage α ρ) (zero : Excluded β ρ)

include first second sep fixed dim D E one zero in
theorem even_bound : finrank k M ≤ finrank k Y + 1 := by
  obtain ⟨L⟩ := line_exists ρ U fixed dim
  exact dimension_bound τ ρ _ υ α β L D E
    (quotient_coordinates τ υ α β ρ U fixed first second sep) one zero

include first second sep fixed dim D E one zero in
theorem sharp_bound [CharP k 2] [Nontrivial Y] (w : Fin 3 → G)
    (bar : (w 0)^2 * (w 1)^2 * (w 2)^2 = 1)
    (a : Nonempty (Axes υ α w)) (b : Nonempty (Axes τ β w))
    (n : Excluded τ ρ) (m : Excluded υ ρ) : finrank k M ≤ finrank k Y := by
  obtain ⟨L⟩ := line_exists ρ U fixed dim
  exact three_bound τ ρ _ υ L w (by rw [bar,map_one])
    (quotient_coordinates τ υ α β ρ U fixed first second sep)
    (quotient_axes τ υ α β ρ U fixed first second sep w a b)
    (unique_quotient τ ρ _ α L D one) (excluded_quotient υ ρ _ β L E zero) n m

end
end ACSP.Hurwitz.LevelSpace
