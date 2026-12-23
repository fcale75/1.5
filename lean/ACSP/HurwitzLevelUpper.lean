import ACSP.HurwitzLevelCoefficients

/-!
# Upper bounds for the level with binary coefficients

These deductions are conditional on the finite model comparisons,
the separation by even coordinates, the untwisted exclusions and
the indicated cohomology dimensions. Only one nontrivial cubic
twist is needed. Duality exchanges the two simple models at three
and preserves each of them at five.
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

structure Models (τ : G →* V ≃ₗ[k] V) (υ : G →* W ≃ₗ[k] W)
    (α β : G →* Y ≃ₗ[k] Y) where
  first : Essential τ α ∨ Essential υ α
  second : Essential τ β ∨ Essential υ β
  left : EvenData τ α
  right : EvenData υ β

structure LevelData (R : Reduction N G) (t : k) (root : t^2+t+1 = 0)
    (τ : G →* V ≃ₗ[k] V) (υ : G →* W ≃ₗ[k] W) (α β : G →* Y ≃ₗ[k] Y) where
  models : Models τ υ α β
  sep₀ : Separates (M := ↥(R.piece (1 : k))) α β (R.onPiece 1) (R.fixed 1)
  sep : Separates (M := ↥(R.piece t)) α β (R.onPiece t) (R.fixed t)
  no : Subsingleton (equivariant (Rep.trivial k H k) N)
  plain₁ : Subsingleton (maps (R.coefficients τ 1) N)
  plain₂ : Subsingleton (maps (R.coefficients υ 1) N)
  even₁ : finrank k (H1 (R.coefficients α (character t root))) = 1
  even₂ : finrank k (H1 (R.coefficients β (character t root))) = 0

namespace LevelData
variable [Finite G] (D : LevelData R t root τ υ α β)

include D in
theorem trivial : Subsingleton (R.piece (1 : k)) := by
  have := R.piece_finite (1 : k)
  exact plain_zero (M := ↥(R.piece (1 : k))) τ υ α β (R.onPiece 1) (R.fixed 1)
    D.models.first D.models.second D.sep₀ (R.no_fixed D.no)
    ((R.plain τ).exclude D.plain₁) ((R.plain υ).exclude D.plain₂)

variable [CharP k 2] [FiniteDimensional k V] [FiniteDimensional k W]
    [FiniteDimensional k Y] [PerfectRing k 2]

omit [PerfectRing k 2] in
theorem nontrivial {z : k} (h : z^2+z+1 = 0) : z ≠ 1 := by
  intro e
  rw [e,one_pow,CharTwo.add_self_eq_zero,zero_add] at h
  exact one_ne_zero h

include D in
theorem upper : finrank F (H1 (Rep.trivial F N F)) ≤ 2 * (finrank k Y + 1) := by
  have := R.piece_finite t
  have := R.coefficients_finite α (character t root)
  have := R.coefficients_finite β (character t root)
  rw [R.binary_dimension t root D.trivial]
  exact Nat.mul_le_mul_left 2 (even_bound (M := ↥(R.piece t)) τ υ α β (R.onPiece t)
    (R.fixed t) D.models.first D.models.second D.sep (fun g _ h => h g)
    (R.fixed_line t root) D.models.left D.models.right
    ((R.twisted t α root).unique (nontrivial root) D.even₁)
    ((R.twisted t β root).vanishing (nontrivial root) D.even₂))

include D in
theorem sharp [Nontrivial Y] (w : Fin 3 → G)
    (bar : (w 0)^2 * (w 1)^2 * (w 2)^2 = 1)
    (a : Nonempty (Axes υ α w)) (b : Nonempty (Axes τ β w))
    (s₁ : finrank k (H1 (R.coefficients τ (character t root))) = 0)
    (s₂ : finrank k (H1 (R.coefficients υ (character t root))) = 0) :
    finrank F (H1 (Rep.trivial F N F)) ≤ 2 * finrank k Y := by
  have := R.piece_finite t
  have := R.coefficients_finite α (character t root)
  have := R.coefficients_finite β (character t root)
  have := R.coefficients_finite τ (character t root)
  have := R.coefficients_finite υ (character t root)
  rw [R.binary_dimension t root D.trivial]
  exact Nat.mul_le_mul_left 2 (sharp_bound (M := ↥(R.piece t)) τ υ α β (R.onPiece t)
    (R.fixed t) D.models.first D.models.second D.sep (fun g _ h => h g)
    (R.fixed_line t root) D.models.left D.models.right
    ((R.twisted t α root).unique (nontrivial root) D.even₁)
    ((R.twisted t β root).vanishing (nontrivial root) D.even₂) w bar a b
    ((R.twisted t τ root).vanishing (nontrivial root) s₁)
    ((R.twisted t υ root).vanishing (nontrivial root) s₂))

end LevelData

end
end ACSP.Hurwitz.LevelSpace
