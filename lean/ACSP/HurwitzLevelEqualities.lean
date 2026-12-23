import ACSP.HurwitzExtensionLower

/-!
# Conditional equalities at the first two odd levels

The upper and lower bounds are on binary cohomology of the same
subgroup of the two-generator presentation. The hypotheses still
include the finite and arithmetic comparisons in LevelData. At
five the extra extension needs the stated generator columns and
generation by any vector nonzero on the top quotient.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

open groupCohomology LevelCharacters
variable {V W Y : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {τ : G →* V ≃ₗ[k] V} {υ : G →* W ≃ₗ[k] W}
    {α β : G →* Y ≃ₗ[k] Y} {R : Reduction N G} {t : k} {root : t^2+t+1 = 0}

open Weil
namespace LevelData
variable [Finite G] [CharP k 2] [PerfectRing k 2]
    [FiniteDimensional k V] [FiniteDimensional k W] [FiniteDimensional k Y]
    (D : LevelData R t root τ υ α β)

include D in
theorem three (size : finrank k Y = 14) (w : Fin 3 → G)
    (bar : (w 0)^2 * (w 1)^2 * (w 2)^2 = 1)
    (a : Nonempty (Axes υ α w)) (b : Nonempty (Axes τ β w))
    (s₁ : finrank k (H1 (R.coefficients τ (character t root))) = 0)
    (s₂ : finrank k (H1 (R.coefficients υ (character t root))) = 0)
    (full : ∀ U, Stable α U → (∃ u ∈ U, u ∉ D.models.left.j.range) → U = ⊤) :
    finrank F (H1 (Rep.trivial F N F)) = 28 ∧
      finrank k (R.piece t) = 14 ∧ finrank k (R.piece (t^2)) = 14 := by
  have : Nontrivial Y := finrank_pos_iff.mp (by rw [size]; decide)
  have hi := D.sharp w bar a b s₁ s₂
  have lo := R.even_lower t root D.models.left D.even₁ s₁ full
  have eq := R.binary_dimension t root D.trivial
  have same : finrank k (R.piece t) = finrank k (R.piece (t^2)) :=
    R.same_dimension t (frobeniusEquiv k 2)
  omega

include D in
theorem five (size : finrank k Y = 63)
    {X : Type} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    (γ : G →* X ≃ₗ[k] X) (b : ℕ → X)
    (cols : Large.Columns64 (W := R.coefficients γ (character t root)) b)
    (e : X →ₗ[k] k) (inv : ∀ g v, e (γ g v) = e v)
    (unit : e (b 0) = 1) (away : ∀ i < 252, 4 ≤ i → e (b i) = 0)
    (dim : finrank k X = 64)
    (full : ∀ U, Stable γ U → (∃ u ∈ U, e u ≠ 0) → U = ⊤) :
    finrank F (H1 (Rep.trivial F N F)) = 128 ∧
      finrank k (R.piece t) = 64 ∧ finrank k (R.piece (t^2)) = 64 := by
  have hi := D.upper
  have lo := R.extension_lower t root γ b cols e inv unit away dim full
  have eq := R.binary_dimension t root D.trivial
  have same : finrank k (R.piece t) = finrank k (R.piece (t^2)) :=
    R.same_dimension t (frobeniusEquiv k 2)
  omega

end LevelData

end
end ACSP.Hurwitz.LevelSpace
