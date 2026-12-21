import ACSP.GoodPrimeGalois
import ACSP.CyclicQuotient

/-! # Selecting a constituent with the same Hecke and central characters

If a vector moves, choose a simple submodule of its cyclic span
on which the same element acts nontrivially.
-/
namespace ACSP.ClassSet
open Weil Generation Picard
noncomputable section
variable {G E k : Type} [Group G] [Field k] [CharZero k] [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] (π : G →* E ≃ₗ[k] E) [Finite π.range]

theorem simple_detects {x : E} (nx : x ≠ 0) (S : Set G) :
    ∃ W ≤ cyclic π x, W ≠ ⊥ ∧ Stable π W ∧
      (∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W) ∧
      ((∀ y ∈ W, ∀ g ∈ S, π g y = y) → ∀ g ∈ S, π g x = x) := by
  by_contra bad
  have test (M : Submodule k E) (miss : x ∉ M)
      (ok : ∀ W ≤ cyclic π x, (∀ y ∈ W, ∀ g ∈ S, π g y = y) → W ≤ M) : False := by
    apply miss
    apply finite_constituents (show Stable π (cyclic π x) from orbit_stable π x) M _ (generator π x).property
    intro W sub st irr
    by_cases hz : W = ⊥
    · exact hz.le.trans bot_le
    apply ok W sub
    by_contra moved
    exact bad ⟨W,sub,hz,st,irr,fun fix => (moved fix).elim⟩
  by_cases fix : ∀ g ∈ S, π g x = x
  · apply nx
    change x ∈ (⊥ : Submodule k E)
    apply finite_constituents (show Stable π (cyclic π x) from orbit_stable π x) ⊥ _ (generator π x).property
    intro W sub st irr
    by_contra notle
    exact bad ⟨W,sub,fun e => notle e.le,st,irr,fun _ => fix⟩
  push Not at fix
  obtain ⟨g,hg,move⟩ := fix
  exact test ((π g).toLinearMap - LinearMap.id).ker
    (fun h => move (sub_eq_zero.mp (LinearMap.mem_ker.mp h)))
    (fun _ _ h y hy => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h y hy g hg)))

end
end ACSP.ClassSet
