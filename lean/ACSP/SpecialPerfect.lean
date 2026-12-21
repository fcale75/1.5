import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.IsPerfect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Perfectness of the split special linear group

Scale two axes by 2 and 1/2. Taking commutators with this element
multiplies a transvection parameter by 3. A diagonal on two axes
is a quotient of two products of three transvections.
-/
namespace ACSP.SplitSL
open Matrix Matrix.SpecialLinearGroup
open scoped commutatorElement

variable {I P : Type*} [Fintype I] [DecidableEq I] [Field P] {i j : I}

noncomputable def w (h : i ≠ j) (a : P) :=
  SpecialLinearGroup.transvection h a * SpecialLinearGroup.transvection h.symm (-a⁻¹) *
    SpecialLinearGroup.transvection h a

theorem w_entries (h : i ≠ j) {a : P} (ha : a ≠ 0) :
    (w h a).val = 1 + single i j a + single j i (-a⁻¹) - single i i 1 - single j j 1 := by
  simp only [w,coe_mul,transvection_coe,Matrix.mul_add,Matrix.add_mul,mul_one,one_mul,
    single_mul_single_same,single_mul_single_of_ne _ _ _ _ h.symm,
    mul_neg,neg_mul,mul_inv_cancel₀ ha,inv_mul_cancel₀ ha,← single_neg]
  abel

theorem diag_eq (h : i ≠ j) {a : P} (ha : a ≠ 0) :
    diag2n h a ha = w h a * (w h 1)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  rw [coe_mul,diag2n_coe,w_entries h one_ne_zero,w_entries h ha]
  ext x y
  rw [diagonal_mul]
  by_cases xi : x = i
  · subst x
    by_cases yi : y = i <;> by_cases yj : y = j <;>
      simp [*,h.symm,eq_comm (a := i) (b := y),
        eq_comm (a := j) (b := y)]
  by_cases xj : x = j
  · subst x
    by_cases yi : y = i <;> by_cases yj : y = j <;>
      simp [*,h.symm,eq_comm (a := i) (b := y),
        eq_comm (a := j) (b := y)]
  simp [xi,xj,Ne.symm xi,Ne.symm xj]

variable [CharZero P]

theorem elementary (h : i ≠ j) (a : P) :
    SpecialLinearGroup.transvection h a ∈ commutator (SpecialLinearGroup I P) := by
  let d := diag2n h (2:P) two_ne_zero
  let u := SpecialLinearGroup.transvection h (a/3)
  have e : d * u = SpecialLinearGroup.transvection h (a+a/3) * d := by
    apply Subtype.ext
    simp only [d,u,coe_mul,diag2n_coe,transvection_coe,Matrix.mul_add,
      Matrix.add_mul,mul_one,one_mul]
    congr 1
    ext x y
    rw [diagonal_mul,mul_diagonal,single_apply,single_apply]
    by_cases hxy : i = x ∧ j = y
    · obtain ⟨rfl,rfl⟩ := hxy; simp [h.symm]; ring
    · rw [ite_eq_right hxy,ite_eq_right hxy,mul_zero,zero_mul]
  have eq : ⁅d,u⁆ = SpecialLinearGroup.transvection h a := by
    rw [commutatorElement_def,e,mul_inv_cancel_right,SpecialLinearGroup.transvection_add]
    exact mul_inv_cancel_right _ _
  rw [← eq]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem perfect [Nontrivial I] : Group.IsPerfect (SpecialLinearGroup I P) := by
  have inW {i j : I} (h : i ≠ j) (a : P) : w h a ∈ commutator (SpecialLinearGroup I P) :=
    mul_mem (mul_mem (elementary _ _) (elementary _ _)) (elementary _ _)
  constructor
  apply top_unique
  intro g _
  apply diagonal_transvection_induction' _ g
  · intro i j h a ha
    rw [diag_eq h ha]
    exact mul_mem (inW _ _) (inv_mem (inW _ _))
  · exact fun _ _ => elementary
  · exact fun _ _ => mul_mem

end ACSP.SplitSL
