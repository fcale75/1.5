import ACSP.KirillovMatrices

/-! # The diagonal condition in the newvector subgroup follows from the root groups -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {S : Subgroup (GL (Fin 2) P)} {r : ℝ}

def generators (S : Subgroup (G)) (r : ℝ) : Prop :=
  (∀ t : P, ‖t‖ ≤ 1 → upper t ∈ S) ∧
  (∀ t : P, ‖t‖ ≤ r → lower t ∈ S) ∧
  (∀ t : Pˣ, ‖t.val‖ = 1 → torus t 1 ∈ S)

theorem generators.torus (h : generators S r) {d : Pˣ}
    (unit : ‖d.val‖ = 1) (near : ‖d.val-1‖ ≤ r) :
    Kirillov.torus d⁻¹ d ∈ S := by
  let g := lower (d.val-1) * upper (1:P)
  have e : g.val 1 1 = d.val := by
    simp [g,lower,upper,Matrix.mul_apply,Fin.sum_univ_two]
  have det : GeneralLinearGroup.det g = 1 := by
    apply Units.ext
    simp [g,GeneralLinearGroup.val_det_apply,det_fin_two,lower,upper]
  have small : ‖-g.val 0 1 / d.val‖ ≤ 1 := by
    rw [norm_div,norm_neg,unit,div_one]
    simp [g,lower,upper,Matrix.mul_apply,Fin.sum_univ_two]
  have tiny : ‖-g.val 1 0 / d.val‖ ≤ r := by
    rw [norm_div,norm_neg,unit,div_one]
    simpa [g,lower,upper,Matrix.mul_apply,Fin.sum_univ_two] using near
  have hg : g ∈ S := S.mul_mem (h.2.1 _ near) (h.1 _ (norm_one.le))
  have id := eliminate g d e
  rw [det,one_div] at id
  rw [← id]
  exact S.mul_mem (S.mul_mem (h.1 _ small) hg) (h.2.1 _ tiny)

theorem generators.unitPivot (h : generators S r) (g : G)
    (b : ‖g.val 0 1‖ ≤ 1) (c : ‖g.val 1 0‖ ≤ r)
    (unit : ‖g.val 1 1‖ = 1) (near : ‖g.val 1 1 - 1‖ ≤ r)
    (det : ‖g.val.det‖ = 1) : g ∈ S := by
  let d := Units.mk0 (g.val 1 1) (norm_pos_iff.mp (by rw [unit]; exact zero_lt_one))
  have hd : ‖d.val‖ = 1 := unit
  have small : ‖-g.val 0 1 / d.val‖ ≤ 1 := by rw [norm_div,norm_neg,hd,div_one]; exact b
  have tiny : ‖-g.val 1 0 / d.val‖ ≤ r := by rw [norm_div,norm_neg,hd,div_one]; exact c
  have diag := S.mul_mem (h.2.2 (GeneralLinearGroup.det g) det) (h.torus hd near)
  rw [torus_mul,one_mul,← div_eq_mul_inv,← eliminate g d rfl,
    S.mul_mem_cancel_right (h.2.1 _ tiny),S.mul_mem_cancel_left (h.1 _ small)] at diag
  exact diag

end
end ACSP.ClassSet.Kirillov
