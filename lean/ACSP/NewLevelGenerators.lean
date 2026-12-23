import ACSP.NewLevelElimination

/-! # Three families of generators for K₁, including level zero -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {S : Subgroup (GL (Fin 2) P)} {r : ℝ}

variable [IsUltrametricDist P]

theorem generators.contains (h : generators S r) (g : G)
    (bound : ∀ i j, ‖g.val i j‖ ≤ 1) (det : ‖g.val.det‖ = 1)
    (c : ‖g.val 1 0‖ ≤ r) (d : ‖g.val 1 1 - 1‖ ≤ r) : g ∈ S := by
  rcases (bound 1 1).eq_or_lt with unit|small
  · exact h.unitPivot g (bound 0 1) c unit d det
  have big : ‖g.val 1 0‖ = 1 := by
    refine (bound 1 0).eq_or_lt.resolve_right fun tiny => ?_
    have l := (mul_le_of_le_one_left (norm_nonneg _) (bound 0 0)).trans_lt small
    have u := (mul_le_of_le_one_left (norm_nonneg _) (bound 0 1)).trans_lt tiny
    rw [det_fin_two,sub_eq_add_neg] at det
    apply det.not_lt
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_neg,norm_mul,norm_mul]
    exact max_lt l u
  let x := g * upper (1:P)
  have col (i : Fin 2) : x.val i 1 = g.val i 0 + g.val i 1 := by
    simp [x,upper,Matrix.mul_apply,Fin.sum_univ_two]
  have u : ‖x.val 1 1‖ = 1 := by
    have ne := small.trans_eq big.symm
    rw [col,norm_add_eq_max_of_norm_ne_norm ne.ne',max_eq_left ne.le,big]
  have det' : ‖x.val.det‖ = 1 := by
    rw [show x.val = g.val * (upper (1:P)).val from rfl,Matrix.det_mul,norm_mul,det]
    simp [upper,det_fin_two]
  have near : ‖x.val 1 1 - 1‖ ≤ r := by
    rw [sub_eq_add_neg]
    apply (norm_add_le_max _ _).trans
    rw [u,norm_neg,norm_one,max_self,← big]
    exact c
  have b : ‖x.val 0 1‖ ≤ 1 := by
    rw [col]
    exact (norm_add_le_max _ _).trans (max_le (bound _ _) (bound _ _))
  have low : x.val 1 0 = g.val 1 0 := by simp [x,upper,Matrix.mul_apply,Fin.sum_univ_two]
  exact (S.mul_mem_cancel_right (h.1 1 norm_one.le)).mp
    (h.unitPivot x b (low.symm ▸ c) u near det')

omit [IsUltrametricDist P] in
theorem upper_mem {a : ℕ} (pos : 0 ≤ r) {t : P} (ht : ‖t‖ ≤ 1) :
    newLevel r a (upper t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [upper,ht]
  · simp [upper,det_fin_two]
  · simpa [upper] using pow_nonneg pos a
  · simpa [upper] using pow_nonneg pos a

omit [IsUltrametricDist P] in
theorem lower_mem {a : ℕ} (pos : 0 ≤ r) (le : r ≤ 1) {t : P} (ht : ‖t‖ ≤ r^a) :
    newLevel r a (lower t) := by
  have small := ht.trans (pow_le_one₀ pos le)
  refine ⟨?_,?_,ht,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [lower,small]
  · simp [lower,det_fin_two]
  · simpa [lower] using pow_nonneg pos a

omit [IsUltrametricDist P] in
theorem torus_mem {a : ℕ} (pos : 0 ≤ r) {t : Pˣ} (ht : ‖t.val‖ = 1) :
    newLevel r a (torus t 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [torus_val,ht]
  · simp [torus_val,det_fin_two,ht]
  · simpa [torus_val] using pow_nonneg pos a
  · simpa [torus_val] using pow_nonneg pos a

theorem newLevel_iff {a : ℕ} (pos : 0 ≤ r) (le : r ≤ 1) :
    (∀ g, newLevel r a g → g ∈ S) ↔ generators S (r^a) := by
  constructor
  · exact fun h => ⟨fun _ ht => h _ (upper_mem pos ht),
      fun _ ht => h _ (lower_mem pos le ht),fun _ ht => h _ (torus_mem pos ht)⟩
  rintro h g ⟨bound,det,c,d⟩
  exact h.contains g bound det c d

end
end ACSP.ClassSet.Kirillov
