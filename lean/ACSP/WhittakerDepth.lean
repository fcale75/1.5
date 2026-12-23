import ACSP.WhittakerApproximation
import Mathlib.Analysis.Matrix.Normed

/-! # Congruence subgroups for the compact Whittaker test -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist Topology Filter Gelfand
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {P : Type} [NontriviallyNormedField P] [IsUltrametricDist P]
local notation "G" => GL (Fin 2) P
local notation "M" => Matrix (Fin 2) (Fin 2) P
variable {r : Pˣ}

theorem matrixUltra : IsUltrametricDist (Matrix (Fin 2) (Fin 2) P) :=
  by
    apply isUltrametricDist_of_forall_norm_add_le_max_norm
    intro a b
    apply (Matrix.norm_le_iff (le_max_of_le_left (norm_nonneg _))).mpr
    intro i j
    rw [Matrix.add_apply]
    exact (norm_add_le_max _ _).trans (max_le_max
      (Matrix.norm_entry_le_entrywise_sup_norm _) (Matrix.norm_entry_le_entrywise_sup_norm _))

attribute [local instance] matrixUltra

theorem matrix_bound (a b : M) : ‖a*b‖ ≤ ‖a‖ * ‖b‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  apply (norm_add_le_max _ _).trans
  apply max_le <;> rw [norm_mul] <;>
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm _)
      (Matrix.norm_entry_le_entrywise_sup_norm _) (norm_nonneg _) (norm_nonneg _)

omit [IsUltrametricDist P] in
theorem matrix_one_bound : ‖(1 : M)‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem near_bound {g : G} (h : ‖g.val - 1‖ ≤ 1) : ‖g.val‖ ≤ 1 := by
  simpa only [sub_add_cancel] using
    (norm_add_le_max (g.val - 1) 1).trans (max_le h matrix_one_bound)

theorem inv_bound {g : G} (h : ‖g.val - 1‖ < 1) : ‖(g⁻¹).val - 1‖ ≤ ‖g.val - 1‖ := by
  have e : ‖(g⁻¹).val - 1‖ ≤ ‖g.val - 1‖ * ‖(g⁻¹).val‖ := by
    have s := matrix_bound (g.val-1) (g⁻¹).val
    rw [sub_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul,norm_sub_rev] at s
    exact s
  have le : ‖(g⁻¹).val‖ ≤ 1 := by
    by_contra! gt
    have b := e.trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans gt) h)
    have bad := norm_add_le_max ((g⁻¹).val-1) 1
    rw [sub_add_cancel] at bad
    exact (not_lt.mpr bad) (max_lt b (matrix_one_bound.trans_lt gt))
  exact e.trans (mul_le_of_le_one_right (norm_nonneg _) le)

def depth (r : Pˣ) (small : ‖r.val‖ < 1) : Subgroup (G) where
  carrier := {g | ‖g.val - 1‖ ≤ ‖r.val‖}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change ‖g.val - 1‖ ≤ ‖r.val‖ at hg
    change ‖h.val - 1‖ ≤ ‖r.val‖ at hh
    change ‖g.val * h.val - 1‖ ≤ ‖r.val‖
    have b := (matrix_bound g.val (h.val - 1)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (near_bound (hg.trans small.le))).trans hh)
    have e := (norm_add_le_max _ _).trans (max_le b hg)
    rwa [mul_sub,mul_one,sub_add_sub_cancel] at e
  inv_mem' := fun {g} hg => (inv_bound (lt_of_le_of_lt hg small)).trans hg

omit [IsUltrametricDist P] in
theorem depth_entries {g : G} : ‖g.val - 1‖ ≤ ‖r.val‖ ↔
    ‖g.val 0 0 - 1‖ ≤ ‖r.val‖ ∧ ‖g.val 0 1‖ ≤ ‖r.val‖ ∧
    ‖g.val 1 0‖ ≤ ‖r.val‖ ∧ ‖g.val 1 1 - 1‖ ≤ ‖r.val‖ := by
  simp [Matrix.norm_le_iff (norm_nonneg _),Fin.forall_fin_two,and_assoc]

end
end ACSP.ClassSet.Kirillov
