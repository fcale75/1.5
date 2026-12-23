import ACSP.HurwitzEvenLower
import ACSP.HurwitzLargeLower

/-!
# Applying the explicit solution at five

For the extension the top quotient is trivial before the cubic
twist. Thus its two generator multipliers coincide. The explicit
solution already checked on the presentation supplies the lower
bound, without a hypothesis on the dimension of first cohomology.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

open groupCohomology LevelCharacters
variable {V W Y : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {τ : G →* V ≃ₗ[k] V} {υ : G →* W ≃ₗ[k] W}
    {α β : G →* Y ≃ₗ[k] Y}

open Weil
namespace Reduction
variable (R : Reduction N G) (t : k) (root : t^2+t+1 = 0)

omit [N.Normal] in
theorem origin_action (α : G →* Y ≃ₗ[k] Y) (e : Y →ₗ[k] k)
    (inv : ∀ g v, e (α g v) = e v) (i : Gen) (v : Y) :
    e ((R.coefficients α (character t root)).ρ (PresentedGroup.of i) v) = t * e v := by
  change e (t^(cubic (PresentedGroup.of i)).toAdd.val • α (R.p (PresentedGroup.of i)) v) = _
  rw [cubic_generator,show unit.toAdd.val = 1 from rfl,pow_one,map_smul,inv,smul_eq_mul]

theorem extension_lower [Finite G] [CharP k 2] [FiniteDimensional k Y]
    (α : G →* Y ≃ₗ[k] Y) (b : ℕ → Y)
    (cols : Large.Columns64 (W := R.coefficients α (character t root)) b)
    (e : Y →ₗ[k] k) (inv : ∀ g v, e (α g v) = e v)
    (unit : e (b 0) = 1) (away : ∀ i < 252, 4 ≤ i → e (b i) = 0)
    (dim : finrank k Y = 64)
    (full : ∀ U, Stable α U → (∃ u ∈ U, e u ≠ 0) → U = ⊤) :
    128 ≤ finrank F (H1 (Rep.trivial F N F)) := by
  have := R.index
  have : FiniteDimensional F (Characters N) := level_finite N
  have := R.coefficients_finite α (character t root)
  have ne := LevelData.nontrivial root
  obtain ⟨a⟩ := (R.twisted t α root).twist_exists ne
  obtain ⟨s,gen,p,central⟩ := R.lift_unit
  exact Large.lower (W := R.coefficients α (character t root)) b cols e unit away dim
    a.trivial s central t (nz t root) ne (R.scalar t root α s gen p)
    (fun v => (R.origin_action t root α e inv false v).trans
      (R.origin_action t root α e inv true v).symm)
    (fun U st hit => full U (R.untwist_stable t root α U st) hit)

end Reduction

end
end ACSP.Hurwitz.LevelSpace
