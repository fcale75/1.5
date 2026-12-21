import ACSP.InertiaResidue

/-! # Separating two residues by a coefficient of an orbit polynomial -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)

attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
open Polynomial


theorem sub_bound {x y : Ω} : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg,norm_neg] using norm_add_le_max x (-y)

theorem coeff_integral (S : Finset Ω) (bound : ∀ a ∈ S, ‖a‖ ≤ 1) (i : ℕ) :
    ‖(∏ a ∈ S, (X - C a)).coeff i‖ ≤ 1 := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.prod_empty,coeff_one]
    split <;> simp
  | @insert a S ha ih =>
    have hb := bound a (Finset.mem_insert_self _ _)
    have hi := ih (fun x hx => bound x (Finset.mem_insert_of_mem hx))
    rw [Finset.prod_insert ha,sub_mul,coeff_sub,coeff_C_mul]
    apply sub_bound.trans
    refine max_le ?_ ?_
    · cases i with
      | zero => simp
      | succ j => rw [coeff_X_mul]; exact hi j
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hi _)

theorem coeff_separates (S : Finset Ω) {x : Ω} (hx : x ∈ S) (g : G)
    (sep : ∀ a ∈ S, 1 ≤ ‖g x - a‖) (bound : ‖x‖ ≤ 1) :
    ∃ i : ℕ, 1 ≤ ‖g ((∏ a ∈ S, (X - C a)).coeff i) - (∏ a ∈ S, (X - C a)).coeff i‖ := by
  let P := ∏ a ∈ S, (X - C a)
  have root : P.eval x = 0 := by
    unfold P
    rw [eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  have size : 1 ≤ ‖P.eval (g x)‖ := by
    unfold P
    rw [eval_prod,norm_prod]
    simp only [eval_sub,eval_X,eval_C]
    exact Finset.one_le_prod₀ sep
  let Q := P.map g.toRingEquiv.toRingHom - P
  have lower : 1 ≤ ‖Q.eval (g x)‖ := by
    unfold Q
    rw [eval_sub]
    change 1 ≤ ‖(P.map g.toRingEquiv.toRingHom).eval (g.toRingEquiv.toRingHom x) - _‖
    rw [eval_map_apply,root,map_zero,zero_sub,norm_neg]
    exact size
  rw [eval_eq_sum_range] at lower
  obtain ⟨i,_,hi⟩ := exists_norm_finsetSum_le (Finset.range (Q.natDegree + 1))
    (fun i => Q.coeff i * (g x)^i)
  refine ⟨i,?_⟩
  have h := lower.trans hi
  rw [norm_mul,norm_pow,norm_act] at h
  apply le_trans h
  rw [show Q.coeff i = g (P.coeff i) - P.coeff i by
    unfold Q
    rw [coeff_sub,coeff_map]
    rfl]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) bound)

end
end ACSP.LocalInertia
