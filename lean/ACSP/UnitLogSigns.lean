import ACSP.AugmentedUnits

/-! # Independence from the signs of the logarithms

Choose u_w small at every infinite place other than w. In a relation
among the pairs (u_w,1) the exponents sum to zero. If some are positive,
sum the logarithms at just those places. Every nonzero exponent then
contributes a strictly positive term.
-/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain Herbrand Finset
open scoped Classical

theorem sign_relation {I : Type} [Fintype I] (b : I → I → ℝ)
    (zero : ∀ i, ∑ j, b i j = 0) (neg : ∀ i j, j ≠ i → b i j < 0)
    (n : I → ℤ) (sum : ∑ i, n i = 0) (rel : ∀ j, ∑ i, (n i : ℝ) * b i j = 0) :
    ∀ i, n i = 0 := by
  suffices h : ∀ i, n i ≤ 0 from fun i =>
    (sum_eq_zero_iff_of_nonpos (fun j _ => h j)).mp sum i (mem_univ _)
  intro a
  by_contra! ha
  let P := univ.filter fun i => 0 < n i
  have mem (i : I) : i ∈ P ↔ 0 < n i := by simp [P]
  have non : Pᶜ.Nonempty := by
    by_contra h
    have all (i : I) : 0 < n i := (mem i).mp (by
      by_contra out
      exact h ⟨i,mem_compl.mpr out⟩)
    exact (sum_pos (fun i _ => all i) ⟨a,mem_univ _⟩).ne' sum
  have pos (i : I) (hi : i ∈ P) : 0 < (n i : ℝ) * ∑ j ∈ P, b i j := by
    have hn := (mem i).mp hi
    apply mul_pos (by exact_mod_cast hn)
    have lt : ∑ j ∈ Pᶜ, b i j < 0 := sum_neg
      (fun j hj => neg i j (fun eq => mem_compl.mp hj (eq.symm ▸ hi))) non
    have eq := (sum_add_sum_compl P (b i)).trans (zero i)
    linarith
  have weak (i : I) : 0 ≤ (n i : ℝ) * ∑ j ∈ P, b i j := by
    by_cases hi : i ∈ P
    · exact (pos i hi).le
    have hn := not_lt.mp (mt (mem i).mpr hi)
    exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast hn)
      (sum_nonpos fun j hj => (neg i j (by rintro rfl; contradiction)).le)
  have h := sum_pos' (s := univ) (fun i _ => weak i) ⟨a,mem_univ _,pos a ((mem a).mpr ha)⟩
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simp [rel] at h

variable {L : Type} [Field L] [NumberField L]
local notation "W" => InfinitePlace L
local notation "Z" => Multiplicative ℤ

def ordinary (u : (𝓞 L)ˣ) : Lˣ := (emptyUnits u).val

theorem independent_logs (u : W → (𝓞 L)ˣ)
    (small : ∀ i j : W, j ≠ i → Real.log (j (ordinary (u i)).val) < 0)
    (n : W → ℤ) (sum : ∑ i, n i = 0) (prod : ∏ i, ordinary (u i) ^ n i = 1) :
    ∀ i, n i = 0 := by
  let b := fun i j : W => (j.mult : ℝ) * Real.log (j (ordinary (u i)).val)
  apply sign_relation b (fun i => NumberField.Units.sum_mult_mul_log (u i))
    (fun i j h => mul_neg_of_pos_of_neg (by exact_mod_cast j.mult_pos) (small i j h)) n sum
  intro j
  have eq := congrArg (fun a : Lˣ => Real.log (j a.val)) prod
  change Real.log (j (∏ i, ordinary (u i) ^ n i).val) = Real.log (j 1) at eq
  rw [Units.coe_prod,map_prod,Real.log_prod,map_one,Real.log_one] at eq
  · simp_rw [Units.val_zpow_eq_zpow_val,map_zpow₀,Real.log_zpow] at eq
    calc
      _ = (j.mult : ℝ) * ∑ i, (n i : ℝ) * Real.log (j (ordinary (u i)).val) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by rw [eq,mul_zero]
  exact fun i _ => (InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'

end
end ACSP.SquareClasses
