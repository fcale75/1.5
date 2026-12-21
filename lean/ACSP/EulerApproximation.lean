import ACSP.EulerDifference

/-! # A uniform estimate for finite products -/
namespace ACSP.PrimeSeries
noncomputable section
open Filter Topology

variable {ι : Type} {F L : ι → ℂ} {A D : ι → ℝ}

theorem product_error (bounds : ∀ i, ‖F i - 1‖ ≤ A i - 1 ∧
    ‖F i - 1 - L i‖ ≤ A i - 1 - D i) (S : Finset ι) :
    ‖(∏ i ∈ S, F i) - 1‖ ≤ (∏ i ∈ S, A i) - 1 ∧
    ‖(∏ i ∈ S, F i) - 1 - ∑ i ∈ S, L i‖ ≤
      (∏ i ∈ S, A i) - 1 - ∑ i ∈ S, D i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    let P := ∏ j ∈ S, F j
    let Q := ∏ j ∈ S, A j
    have b : ‖(F i-1)*(P-1)‖ ≤ (A i-1)*(Q-1) := by
      rw [norm_mul]
      exact mul_le_mul (bounds i).1 ih.1 (norm_nonneg _) ((norm_nonneg _).trans (bounds i).1)
    rw [Finset.prod_insert h,Finset.prod_insert h,Finset.sum_insert h,Finset.sum_insert h]
    constructor
    · change ‖F i * P - 1‖ ≤ A i * Q - 1
      rw [show F i * P - 1 = (F i - 1)*(P-1) + (F i-1) + (P-1) by ring]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add b (bounds i).1)) ih.1).trans ?_)
      change (A i-1)*(Q-1)+(A i-1)+(Q-1) ≤ A i*Q-1
      exact le_of_eq (by ring)
    · let u := ∑ j ∈ S, L j
      change ‖F i * P - 1 - (L i + u)‖ ≤ _
      rw [show F i * P - 1 - (L i + u) = (F i-1)*(P-1) + (F i-1-L i) + (P-1-u) by ring]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add b (bounds i).2)) ih.2).trans ?_)
      unfold Q
      exact le_of_eq (by ring)

theorem product_remainder (ge : ∀ i, 1 ≤ A i) (S : Finset ι) :
    (∏ i ∈ S, A i) - 1 - (∑ i ∈ S, (A i - 1)) ≤ ((∏ i ∈ S, A i) - 1)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    let Q := ∏ j ∈ S, A j
    have pos : 0 ≤ Q-1 := sub_nonneg.mpr (Finset.one_le_prod₀ fun i _ => ge i)
    have a : 0 ≤ A i - 1 := sub_nonneg.mpr (ge i)
    have le : 0 ≤ (A i-1)*(Q-1) := mul_nonneg a pos
    have sq : (A i-1+(Q-1))^2 ≤ (A i*Q-1)^2 :=
      pow_le_pow_left₀ (add_nonneg a pos) (by linarith) _
    rw [Finset.prod_insert h,Finset.sum_insert h]
    change A i*Q - 1 - _ ≤ _
    change Q - 1 - _ ≤ (Q-1)^2 at ih
    linarith [sq_nonneg (A i-1)]

/-- The error is quadratic in the change of the untwisted Euler product,
up to the contribution of higher prime powers. -/
theorem approximate (x y : ι → ℝ) (z : ι → ℂ) (S : Finset ι)
    (hz : ∀ i, ‖z i‖ ≤ 1) (pos : ∀ i, 0 ≤ x i)
    (le : ∀ i, y i ≤ x i) (lt : ∀ i, x i ≤ 1/2) :
    ‖(∏ i ∈ S, factor (z i) (x i) (y i)) - 1 - ∑ i ∈ S, z i * ↑(x i - y i)‖ ≤
      ((∏ i ∈ S, major (x i) (y i)) - 1)^2 + ∑ i ∈ S, 2*x i*(x i-y i) := by
  have small (i) : x i < 1 := (lt i).trans_lt (by norm_num)
  refine (product_error (L := fun i => z i * ↑(x i-y i))
    (D := fun i => x i-y i) (fun i => factor_bounds (hz i) (pos i) (le i) (small i)) S).2.trans ?_
  have bound := product_remainder (fun i => major_ge_one (le i) (small i)) S
  have add := Finset.sum_le_sum (s := S) (fun i _ => major_error (pos i) (le i) (lt i))
  rw [Finset.sum_sub_distrib] at add
  linarith

end
end ACSP.PrimeSeries
