import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Integral column operations in the split unitary group

Over a valuation ring either x/y or y/x is integral. Hence two
integral additions of columns suffice to clear one specified entry.
When the second ratio is integral, first make the other entry equal
to the one to be cleared. This also works when the other entry is zero.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix
noncomputable section

variable {F : Type*} [Field F] {O : Subring F}
    (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)

include val in
theorem clear_pair (x y : F) : ∃ c d : O, x + d.val * (y + c.val * x) = 0 := by
  by_cases hx : x = 0
  · exact ⟨0,0,by simp [hx]⟩
  by_cases h : y/x ∈ O
  · refine ⟨1 - (⟨_,h⟩ : O),-1,?_⟩
    change x + (-1:F) * (y + (1-y/x)*x) = 0
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hx]
    ring
  have hy : y ≠ 0 := by intro e; exact h (by simp [e])
  have z := (val (y/x)).resolve_left h
  rw [inv_div] at z
  refine ⟨0,-(⟨_,z⟩ : O),?_⟩
  change x + -(x/y) * (y + (0:F)*x) = 0
  rw [zero_mul,add_zero,neg_mul,div_mul_cancel₀ _ hy,add_neg_cancel]

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem change_column {a b : J} (h : a ≠ b) (c : O) :
    (GeneralLinearGroup.map O.subtype (GeneralLinearGroup.transvection a b h c)).val =
      transvection a b c.val := by
  ext i j
  rw [GeneralLinearGroup.map_apply]
  change O.subtype (transvection a b c i j) = _
  simp only [transvection,Matrix.add_apply,Matrix.single_apply,Matrix.one_apply,map_add]
  split_ifs <;> simp

include val in
theorem clear_entry (M : GL J F) (i a b : J) (h : a ≠ b) :
    ∃ C : GL J O, let N := (M * GeneralLinearGroup.map O.subtype C).val
      N i a = 0 ∧ (∀ j l, l ≠ a → l ≠ b → N j l = M.val j l) ∧
        ∀ j, M.val j a = 0 → M.val j b = 0 → N j a = 0 ∧ N j b = 0 := by
  obtain ⟨c,d,e⟩ := clear_pair val (M.val i a) (M.val i b)
  refine ⟨GeneralLinearGroup.transvection a b h c * GeneralLinearGroup.transvection b a h.symm d,?_⟩
  dsimp only
  rw [map_mul,← mul_assoc,Units.val_mul,Units.val_mul,change_column,change_column]
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_transvection_apply_same,mul_transvection_apply_of_ne _ _ _ _ h] using e
  · intro j l h₁ h₂
    rw [mul_transvection_apply_of_ne _ _ _ _ h₁,mul_transvection_apply_of_ne _ _ _ _ h₂]
  · intro j ha hb
    simp [h,h.symm,ha,hb]

include val in
theorem triangularize (M : GL (Fin 3) F) :
    ∃ C : GL (Fin 3) O, (M * GeneralLinearGroup.map O.subtype C).val.IsUpperTriangular := by
  let f := GeneralLinearGroup.map (n := Fin 3) O.subtype
  obtain ⟨C,h₁,_,_⟩ := clear_entry val M 2 0 1 (by decide)
  obtain ⟨D,h₂,same,_⟩ := clear_entry val (M * f C) 2 1 2 (by decide)
  have h₃ := (same 2 0 (by decide) (by decide)).trans h₁
  obtain ⟨E,h₄,_,keep⟩ := clear_entry val (M * f C * f D) 1 0 1 (by decide)
  obtain ⟨h₅,h₆⟩ := keep 2 h₃ h₂
  refine ⟨C*D*E,?_⟩
  change (M * f (C*D*E)).val.IsUpperTriangular
  rw [map_mul,map_mul,← mul_assoc,← mul_assoc]
  intro i j lt
  fin_cases i <;> fin_cases j <;> first | exact h₄ | exact h₅ | exact h₆ | contradiction

end
end ACSP.Picard
