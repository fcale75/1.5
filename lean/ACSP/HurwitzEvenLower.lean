import ACSP.HurwitzSimpleImage

/-!
# A binary lower bound from the two twisted ranks

Surjectivity onto both factors lets us test stability of a space
without a twist. The cubic factor then doubles the dimension in
the bound on binary characters.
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
theorem untwist_stable (α : G →* Y ≃ₗ[k] Y) (U : Submodule k Y)
    (h : stable (R.coefficients α (character t root)) U) : Stable α U := by
  intro g x hx
  obtain ⟨s,e⟩ := R.onto (1,g)
  have a : cubic s = 1 := congrArg Prod.fst e
  have b : R.p s = g := congrArg Prod.snd e
  have hs : t^(cubic s).toAdd.val • α (R.p s) x ∈ U := h s x hx
  rw [a,b,show (1 : C₃).toAdd.val = 0 from rfl,pow_zero,one_smul] at hs
  exact hs

omit [N.Normal] in
theorem scalar (α : G →* Y ≃ₗ[k] Y) (s : H) (gen : cubic s = unit) (p : R.p s = 1)
    (y : R.coefficients α (character t root)) :
    (R.coefficients α (character t root)).ρ s y = t • y := by
  change t^(cubic s).toAdd.val • α (R.p s) y = t • (y : Y)
  rw [gen,show unit.toAdd.val = 1 from rfl,pow_one,p,map_one]
  rfl

include root in
theorem nz : t ≠ 0 := by
  intro e
  simpa [e] using cube_scalar t root

theorem even_lower [Finite G] [CharP k 2] [FiniteDimensional k V] [FiniteDimensional k Y]
    (D : EvenData τ α)
    (one : finrank k (H1 (R.coefficients α (character t root))) = 1)
    (zero : finrank k (H1 (R.coefficients τ (character t root))) = 0)
    (full : ∀ U, Stable α U → (∃ u ∈ U, u ∉ D.j.range) → U = ⊤) :
    2 * finrank k Y ≤ finrank F (H1 (Rep.trivial F N F)) := by
  have := R.index
  have : FiniteDimensional F (Characters N) := level_finite N
  have := R.coefficients_finite α (character t root)
  have := R.coefficients_finite τ (character t root)
  have ne := LevelData.nontrivial root
  obtain ⟨a⟩ := (R.twisted t α root).twist_exists ne
  obtain ⟨b⟩ := (R.twisted t τ root).twist_exists ne
  let j : (R.coefficients τ (character t root)) →ₗ[k] (R.coefficients α (character t root)) := D.j
  have eq (g : H) (v : R.coefficients τ (character t root)) :
      (R.coefficients α (character t root)).ρ g (j v) =
        j ((R.coefficients τ (character t root)).ρ g v) := by
    revert v
    change ∀ v : V, t^(cubic g).toAdd.val • α (R.p g) (D.j v) =
      D.j (t^(cubic g).toAdd.val • τ (R.p g) v)
    intro v
    rw [D.equiv,map_smul]
  obtain ⟨f,sp⟩ := spans_even a one j D.embed eq (no_character b zero)
    (fun U h hit => full U (R.untwist_stable t root α U h) hit)
  obtain ⟨s,gen,p,_⟩ := R.lift_unit
  exact binary_lower f.val f.property sp s t (nz t root) ne (R.scalar t root α s gen p)

end Reduction

end
end ACSP.Hurwitz.LevelSpace
