import ACSP.SplitDepth
import ACSP.UpperUnits
import ACSP.DivisionBall

/-! # Moving the principal subgroup into the centre times the newvector subgroup

Conjugate by diag(1,m). The bottom left entry is divisible by m².
Dividing by the bottom right entry changes the matrix by a principal scalar.
-/
namespace ACSP.ClassSet
open Matrix Filter Topology Detection Picard Weil Sp.Line
noncomputable section
variable {P k Y : Type} [NormedField P] [IsUltrametricDist P] [Field k]
    [AddCommGroup Y] [Module k Y]

/-- The usual K₁ condition on the bottom row, for a uniformizer of norm r. -/
def newLevel (r : ℝ) (a : ℕ) (g : GL (Fin 2) P) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ‖g.val.det‖ = 1 ∧
    ‖g.val 1 0‖ ≤ r^a ∧ ‖g.val 1 1 - 1‖ ≤ r^a

def moveDiagonal (u : Pˣ) := diagGL ![1,u]

theorem principal_newLevel {O : Subring P} (bound : ∀ z ∈ O, ‖z‖ ≤ 1)
    {m : ℕ} (u : Pˣ) (hu : u.val = (m:P)) {r : ℝ} (le : ‖u.val‖ ≤ r) (lt : r < 1)
    {a : ℕ} (ha : a ≤ 2) {g : GL (Fin 2) P} (hg : g ∈ principalGL O m) :
    ∃ c : Pˣ, ‖c.val - 1‖ < 1 ∧ ∃ h : GL (Fin 2) P, newLevel r a h ∧
      moveDiagonal u * g * (moveDiagonal u)⁻¹ = GeneralLinearGroup.scalar (Fin 2) c * h := by
  obtain ⟨M,hm,eq⟩ := hg
  have b (i j) : ‖M i j‖ ≤ 1 := bound _ (mem_integralRing.mp hm i j)
  let x := moveDiagonal u * g * (moveDiagonal u)⁻¹
  have diag (i : Fin 2) : ‖x.val i i - 1‖ < 1 := by
    have id : x.val i i = g.val i i := by
      unfold x moveDiagonal
      rw [diag_conj, mul_comm _ (g.val i i),mul_assoc,Units.mul_inv,mul_one]
    rw [id,eq,Matrix.add_apply,one_apply_eq,add_sub_cancel_left,Matrix.smul_apply,
      smul_eq_mul,← hu,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (b i i)).trans_lt (le.trans_lt lt)
  have upper : ‖x.val 0 1‖ ≤ 1 := by
    unfold x moveDiagonal
    rw [diag_conj,eq]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply_ne (by decide : (0:Fin 2) ≠ 1),
      zero_add,Matrix.cons_val_zero,Matrix.cons_val_one,Units.val_one,one_mul,← hu,
      mul_comm u.val (M 0 1),mul_assoc,Units.mul_inv,mul_one]
    exact b _ _
  have lower : ‖x.val 1 0‖ ≤ r^2 := by
    unfold x moveDiagonal
    rw [diag_conj,eq]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply_ne (by decide : (1:Fin 2) ≠ 0),
      zero_add,Matrix.cons_val_zero,Matrix.cons_val_one,inv_one,Units.val_one,mul_one,← hu]
    rw [← mul_assoc,← pow_two,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) (b 1 0)).trans (pow_le_pow_left₀ (norm_nonneg _) le 2)
  have pos := (norm_nonneg _).trans le
  have sub : r^2 < 1 := pow_lt_one₀ pos lt (by decide)
  have det : ‖x.val.det‖ = 1 := by
    rw [det_fin_two]
    have big : ‖x.val 0 0 * x.val 1 1‖ = 1 := by
      rw [norm_mul,small_unit (diag 0),small_unit (diag 1),one_mul]
    have tiny : ‖x.val 0 1 * x.val 1 0‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) upper).trans_lt (lower.trans_lt sub)
    rw [sub_eq_add_neg]
    have ne : ‖x.val 0 0 * x.val 1 1‖ ≠ ‖-(x.val 0 1 * x.val 1 0)‖ := by
      rw [norm_neg,big]; exact tiny.ne'
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ne,big,norm_neg,max_eq_left tiny.le]
  let c := Units.mk0 (x.val 1 1) (norm_pos_iff.mp (by rw [small_unit (diag 1)]; exact zero_lt_one))
  let h := GeneralLinearGroup.scalar (Fin 2) c⁻¹ * x
  have hm (i j) : h.val i j = (c⁻¹).val * x.val i j := by
    unfold h
    rw [Units.val_mul,GeneralLinearGroup.coe_scalar,scalar_apply,diagonal_mul]
  have inv : ‖(c⁻¹).val‖ = 1 := by
    rw [Units.val_inv_eq_inv_val,norm_inv,small_unit (x := c.val) (diag 1),inv_one]
  have norm (i j) : ‖h.val i j‖ = ‖x.val i j‖ := by rw [hm,norm_mul,inv,one_mul]
  refine ⟨c,diag 1,h,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j
    rw [norm]
    fin_cases i <;> fin_cases j
    · exact (small_unit (diag 0)).le
    · exact upper
    · exact lower.trans sub.le
    · exact (small_unit (diag 1)).le
  · change ‖(GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) c⁻¹ * x)).val‖ = 1
    rw [map_mul,GeneralLinearGroup.det_scalar,Units.val_mul,Units.val_pow_eq_pow_val,
      GeneralLinearGroup.val_det_apply,norm_mul,norm_pow,inv,one_pow,one_mul,det]
  · rw [norm]
    exact lower.trans (pow_le_pow_of_le_one pos lt.le ha)
  · rw [hm,show x.val 1 1 = c.val from rfl,Units.inv_mul,sub_self,norm_zero]
    exact pow_nonneg pos _
  · unfold h
    rw [map_inv,mul_inv_cancel_left]

end
end ACSP.ClassSet
