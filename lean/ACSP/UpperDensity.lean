import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Upper natural density

The numerator counts a set of places among the places under consideration.
The denominator counts *all* places up to the same bound on the norm.
This convention also works when the index type omits bad places.
-/
namespace ACSP
open Filter
open scoped Classical
noncomputable section

structure Counting (J : Type*) where
  places : ℕ → Finset J
  total : ℕ → ℕ
  grows : Tendsto total atTop atTop

namespace Counting
variable {J : Type*} (C : Counting J)

def count (n : ℕ) (S : Set J) : ℝ := ((C.places n).filter (· ∈ S)).card

theorem mono (n : ℕ) {S T : Set J} (h : S ⊆ T) : C.count n S ≤ C.count n T := by
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hx => h hx))

theorem union_le (n : ℕ) (S T : Set J) :
    C.count n (S ∪ T) ≤ C.count n S + C.count n T := by
  unfold count
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union] at hj ⊢
  exact hj.2.imp (And.intro hj.1) (And.intro hj.1)

def Positive (S : Set J) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε * C.total n < C.count n S

def full : Filter J where
  sets := {S | ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, C.count n Sᶜ ≤ ε * C.total n}
  univ_sets := by
    intro ε h
    exact Eventually.of_forall fun n => by
      simpa [count] using mul_nonneg h.le (Nat.cast_nonneg (α := ℝ) (C.total n))
  sets_of_superset := by
    intro S T h e ε hε
    exact (h ε hε).mono fun n hn => (C.mono _ (Set.compl_subset_compl.mpr e)).trans hn
  inter_sets := by
    intro S T h g ε hε
    filter_upwards [h _ (half_pos hε),g _ (half_pos hε)] with n hs ht
    rw [Set.compl_inter]
    exact (C.union_le _ _ _).trans (by linarith)

theorem frequently {p : J → Prop} :
    (∃ᶠ j in C.full, p j) ↔ C.Positive {j | p j} := by
  have e : {j | ¬p j}ᶜ = {j | p j} := by ext; simp
  change (¬∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    C.count n {j | ¬p j}ᶜ ≤ ε * C.total n) ↔ _
  rw [e]
  simp only [Positive, not_forall, exists_prop, Filter.Frequently, not_lt]

theorem neBot : C.full.NeBot ↔ C.Positive Set.univ := by
  rw [← frequently_true_iff_neBot, C.frequently]
  rfl

theorem le_cofinite : C.full ≤ cofinite := by
  intro S h
  have hf := mem_cofinite.mp h
  intro ε hε
  have lim : Tendsto (fun n => (C.total n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.grows
  filter_upwards [lim.eventually (eventually_ge_atTop ((hf.toFinset.card : ℝ) / ε))]
    with n hn
  apply le_trans _ ((div_le_iff₀' hε).mp hn)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj
  exact hf.mem_toFinset.mpr hj.2

theorem Positive.cofinite {D : Counting J} {S T : Set J} (h : D.Positive S)
    (ht : Tᶜ.Finite) : D.Positive (S ∩ T) := by
  have hs : ∃ᶠ j in D.full, j ∈ S := D.frequently.mpr h
  exact (D.frequently (p := fun j => j ∈ S ∧ j ∈ T)).mp
    (hs.and_eventually (D.le_cofinite (mem_cofinite.mpr ht)))

end Counting
end
end ACSP
