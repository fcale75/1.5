import ACSP.HurwitzCubicSummand

/-!
# Bounds for the two nontrivial characters

The inputs from the computation are just 1 and 0, the dimensions
of H¹ for the two even models with the chosen cubic twist.
-/
namespace ACSP.Hurwitz.FixedLine
open Words LevelCharacters groupCohomology
noncomputable section
variable {k : Type} [Field k] {N : Subgroup H} [N.Normal]

structure Twist (V : Rep.{0} k H) (N : Subgroup H) where
  trivial : ∀ n : N, ∀ v : V, V.ρ n.val v = v
  z : H
  central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N
  t : k
  ne : t ≠ 1
  scalar : ∀ v : V, V.ρ z v = t • v

variable {G V M P Y W : Type} [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [AddCommGroup P] [Module k P] [AddCommGroup Y] [Module k Y]
    [AddCommGroup W] [Module k W]
    {τ : G →* V ≃ₗ[k] V} {ρ : G →* M ≃ₗ[k] M} {σ : G →* P ≃ₗ[k] P}
    {υ : G →* W ≃ₗ[k] W} {α β : G →* Y ≃ₗ[k] Y}
    {A B : Rep.{0} k H} [FiniteDimensional k A] [FiniteDimensional k B]
    [FiniteDimensional k M] [FiniteDimensional k V] [FiniteDimensional k W]
    [FiniteDimensional k Y]

theorem summand_bound (L : Line ρ σ) (D : EvenData τ α) (E : EvenData υ β)
    (coords : Coordinates τ σ υ Y)
    (X : Summand α ρ A N) (Z : Summand β ρ B N) (a : Twist A N) (b : Twist B N)
    (one : Module.finrank k (H1 A) = 1) (zero : Module.finrank k (H1 B) = 0) :
    Module.finrank k M ≤ Module.finrank k Y + 1 := by
  have h := unique_summand α ρ X ((maps_dimension a.trivial a.z a.central a.t a.ne a.scalar).trans one)
  have n := exclude_summand β ρ Z (exclude_twisted b.trivial b.z b.central b.t b.ne b.scalar zero)
  exact dimension_bound τ ρ σ υ α β L D E coords h n

omit [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k V]
    [FiniteDimensional k W] [FiniteDimensional k Y] in
theorem trivial_summand (coords : Coordinates τ ρ υ Y)
    (X : Summand τ ρ A N) (Z : Summand υ ρ B N)
    (a : Subsingleton (maps A N)) (b : Subsingleton (maps B N)) :
    Subsingleton M :=
  trivial_part τ ρ υ coords (exclude_summand τ ρ X a) (exclude_summand υ ρ Z b)

end
end ACSP.Hurwitz.FixedLine
