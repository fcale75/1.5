import ACSP.HilbertSteinberg

/-! # The two Iwahori orbits of the bottom row

Up to a scalar the row (x,y) reduces to (0,1) precisely when |x| < |y|.
The characteristic function of this orbit will survive the quotient
of the unnormalized induction by the determinant character. -/
namespace ACSP.LocalGroups.Steinberg
open IsUltrametricDist Matrix Topology Filter ClassSet
noncomputable section
variable {K : Type} [NormedField K] [IsUltrametricDist K]
local notation "G" => GL (Fin 2) K

def cell (g : G) : Prop := ‖g.val 1 0‖ < ‖g.val 1 1‖

def lowerSmall (k : G) : Prop :=
  ‖k.val 0 0‖ = 1 ∧ ‖k.val 1 1‖ = 1 ∧ ‖k.val 0 1‖ ≤ 1 ∧ ‖k.val 1 0‖ < 1

omit [IsUltrametricDist K] in
theorem cell_left (g h : G) (zero : h.val 1 0 = 0) (nz : h.val 1 1 ≠ 0) :
    cell (h*g) ↔ cell g := by
  simp only [cell,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,zero,zero_mul,
    zero_add,norm_mul]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.mpr nz)

theorem cell_right (g k : G) (h : lowerSmall k) : cell (g*k) ↔ cell g := by
  obtain ⟨a,d,b,c⟩ := h
  let x := g.val 1 0
  let y := g.val 1 1
  have xa : ‖x*k.val 0 0‖ = ‖x‖ := by rw [norm_mul,a,mul_one]
  have yd : ‖y*k.val 1 1‖ = ‖y‖ := by rw [norm_mul,d,mul_one]
  have xb : ‖x*k.val 0 1‖ ≤ ‖x‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) b
  have yc : ‖y*k.val 1 0‖ ≤ ‖y‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) c.le
  simp only [cell,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
  change ‖x*k.val 0 0 + y*k.val 1 0‖ < ‖x*k.val 0 1 + y*k.val 1 1‖ ↔ ‖x‖ < ‖y‖
  by_cases lt : ‖x‖ < ‖y‖
  · have z : ‖y*k.val 1 0‖ < ‖y‖ := by
      rw [norm_mul]; exact (mul_lt_mul_of_pos_left c ((norm_nonneg _).trans_lt lt)).trans_eq (mul_one _)
    have l := (xb.trans_lt lt).trans_eq yd.symm
    rw [norm_add_eq_max_of_norm_ne_norm l.ne,max_eq_right l.le,yd]
    exact iff_of_true ((norm_add_le_max _ _).trans_lt (max_lt (xa.trans_lt lt) z)) lt
  refine iff_of_false (not_lt.mpr ?_) lt
  have le := le_of_not_gt lt
  apply (norm_add_le_max _ _).trans
  apply (max_le xb (yd.trans_le le)).trans
  by_cases n : ‖x‖ = 0
  · rw [n]; exact norm_nonneg _
  have z : ‖y*k.val 1 0‖ < ‖x‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left c (lt_of_le_of_ne (norm_nonneg _) (Ne.symm n))).trans_eq (mul_one _))
  rw [norm_add_eq_max_of_norm_ne_norm (z.trans_eq xa.symm).ne',
    max_eq_left (z.trans_eq xa.symm).le,xa]

theorem lowerSmall_near : ∀ᶠ k : G in 𝓝 1, lowerSmall k := by
  have near (i j : Fin 2) :
      ∀ᶠ k : G in 𝓝 1, ‖k.val i j - (1 : Matrix (Fin 2) (Fin 2) K) i j‖ < 1 :=
    (Metric.tendsto_nhds.mp (Units.continuous_val.matrix_elem i j).continuousAt 1
      zero_lt_one).mono fun k h => by rwa [dist_eq_norm] at h
  have diag (i : Fin 2) : ∀ᶠ k : G in 𝓝 1, ‖k.val i i‖ = 1 := by
    filter_upwards [near i i] with k h
    rw [Matrix.one_apply_eq] at h
    have lt := h.trans_eq (norm_one (α := K)).symm
    have e := norm_add_eq_max_of_norm_ne_norm lt.ne
    rwa [sub_add_cancel,max_eq_right lt.le,norm_one] at e
  filter_upwards [diag 0,diag 1,near 0 1,near 1 0] with k a b c d
  simp only [Matrix.one_apply_ne (by decide : (0:Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1:Fin 2) ≠ 0),sub_zero] at c d
  exact ⟨a,b,c.le,d⟩

end
end ACSP.LocalGroups.Steinberg
