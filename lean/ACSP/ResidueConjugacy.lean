import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.FieldTheory.Perfect

/-!
# Conjugacy in SL₂ over a finite field of characteristic two

For nonzero trace the columns v and gv give a companion matrix.
A square root normalizes their determinant. Trace zero gives an
involution or the identity. Squaring before comparing conjugacy
classes handles both cases at once.
-/
namespace ACSP.SimpleTrace
open Matrix Matrix.SpecialLinearGroup
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 2]
local notation "SL" => SpecialLinearGroup (Fin 2) F

def companion (t : F) : SL := ⟨!![0,-1;1,t],by simp [det_fin_two]⟩

omit [Fintype F] in
private theorem frame (g : SL) (nonzero : g.val.trace ≠ 0) :
    ∃ X : Matrix (Fin 2) (Fin 2) F, X.det ≠ 0 ∧
      g.val * X = X * (companion g.val.trace).val := by
  induction g using fin_two_induction with
  | h a b c d det =>
    let P := fun x y : F => !![x,a*x+b*y; y,c*x+d*y]
    have some : ∃ x y, (P x y).det ≠ 0 := by
      by_cases hc : c ≠ 0
      · exact ⟨1,0,by simpa [P,det_fin_two] using hc⟩
      by_cases hb : b ≠ 0
      · exact ⟨0,1,by simpa [P,det_fin_two] using hb⟩
      have h : a ≠ d := by simpa [trace_fin_two,CharTwo.add_eq_zero] using nonzero
      exact ⟨1,1,by simpa [P,det_fin_two,not_ne_iff.mp hc,not_ne_iff.mp hb,sub_eq_zero] using h.symm⟩
    obtain ⟨x,y,h⟩ := some
    refine ⟨P x y,h,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,companion,trace_fin_two]
    · linear_combination -x * det
    · linear_combination -y * det

theorem conjugate_companion (g : SL) (nonzero : g.val.trace ≠ 0) :
    IsConj (companion g.val.trace) g := by
  obtain ⟨X,nz,eq⟩ := frame g nonzero
  obtain ⟨c,hc⟩ := (frobeniusEquiv F 2).surjective X.det⁻¹
  let Y : SL := ⟨c • X,by rw [det_smul,Fintype.card_fin,show c^2 = _ from hc,inv_mul_cancel₀ nz]⟩
  apply isConj_iff.mpr
  refine ⟨Y,?_⟩
  have h : Y * companion g.val.trace = g * Y := by
    apply Subtype.ext
    change (c • X) * (companion g.val.trace).val = g.val * (c • X)
    rw [Matrix.smul_mul,Matrix.mul_smul,eq]
  rw [h,mul_inv_cancel_right]

omit [Fintype F] in
theorem trace_zero (g : SL) (zero : g.val.trace = 0) : g^2 = 1 := by
  have eq : g⁻¹ = g := by
    rw [trace_fin_two,CharTwo.add_eq_zero] at zero
    apply Subtype.ext
    rw [coe_inv,adjugate_fin_two,CharTwo.neg_eq,CharTwo.neg_eq]
    rw [zero]
    simpa only [zero] using (eta_fin_two g.val).symm
  rw [sq,← inv_mul_cancel g,eq]

omit [Fintype F] in
theorem trace_square (g : SL) : (g^2).val.trace = g.val.trace^2 := by
  rw [coe_pow,sq,trace_fin_two,trace_fin_two,Matrix.mul_apply,Matrix.mul_apply,
    Fin.sum_univ_two,Fin.sum_univ_two,add_pow_char]
  rw [mul_comm (g.val 1 0) (g.val 0 1)]
  have h := CharTwo.add_self_eq_zero (g.val 0 1 * g.val 1 0)
  linear_combination h

theorem conjugate_power (g : SL) :
    IsConj ((g ^ Fintype.card F)^2) ((g⁻¹)^2) := by
  rw [← pow_mul,mul_comm,pow_mul,inv_pow]
  by_cases h : g.val.trace = 0
  · rw [trace_zero g h,one_pow,inv_one]
  have nz : (g^2).val.trace ≠ 0 := by rw [trace_square]; exact pow_ne_zero _ h
  have e₁ : ((g^2) ^ Fintype.card F).val.trace = (g^2).val.trace := by
    rw [coe_pow,FiniteField.trace_pow_card,FiniteField.pow_card]
  have e₂ : ((g^2)⁻¹).val.trace = (g^2).val.trace := by
    rw [coe_inv,adjugate_fin_two,trace_fin_two,trace_fin_two]
    simp [add_comm]
  have a := conjugate_companion ((g^2) ^ Fintype.card F) (e₁ ▸ nz)
  have b := conjugate_companion ((g^2)⁻¹) (e₂ ▸ nz)
  rw [e₁] at a
  rw [e₂] at b
  exact a.symm.trans b

end
end ACSP.SimpleTrace
