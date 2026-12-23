import ACSP.OddTowerEmbedding

/-! # Replacing one row by a linear combination of the rows

The new row has coefficient d on the old one. The other coefficients
are arbitrary. These operations will reduce a matrix while leaving
each previously settled row unchanged.
-/
namespace ACSP.Sp.PlaneTest
open Matrix
open scoped Matrix
variable {I P : Type*} [Fintype I] [DecidableEq I] [Field P]

def replaceRow (j : I) (d : P) (f : I → P) : Matrix I I P :=
  of fun i l => if i = j then (if l = j then d else f l) else (1 : Matrix I I P) i l

omit [Fintype I] in
theorem other_row (j : I) (d : P) (f : I → P) {i : I} (hi : i ≠ j) (l : I) :
    replaceRow j d f i l = (1 : Matrix I I P) i l := by simp [replaceRow,hi]

theorem other_product (j : I) (d : P) (f : I → P) {i : I} (hi : i ≠ j)
    (M : Matrix I I P) (l : I) : (replaceRow j d f * M) i l = M i l := by
  rw [Matrix.mul_apply]
  simp [other_row j d f hi,Matrix.one_apply]

theorem replace_mul (j : I) (d e : P) (f g : I → P) :
    replaceRow j d f * replaceRow j e g = replaceRow j (d * e) (d • g + f) := by
  ext i l
  by_cases h : i = j
  · subst i
    rw [Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have eq : ∀ a ∈ Finset.univ.erase j, replaceRow j d f j a * replaceRow j e g a l =
        if a = l then f a else 0 := by
      intro a ha
      have ne := (Finset.mem_erase.mp ha).1
      simp [replaceRow,ne,Matrix.one_apply]
    rw [Finset.sum_congr rfl eq]
    by_cases hl : l = j <;> simp [replaceRow,hl]
  rw [other_product _ _ _ h,other_row _ _ _ h,other_row _ _ _ h]

omit [Fintype I] in
theorem replace_id (j : I) : replaceRow j (1:P) 0 = 1 := by
  ext i l
  by_cases h : i = j
  · subst i; simp [replaceRow,Matrix.one_apply,eq_comm]
  exact other_row _ _ _ h l

def edit (j : I) (d : Pˣ) (f : I → P) : GL I P :=
  ⟨replaceRow j d.val f,replaceRow j (d⁻¹).val (-((d⁻¹).val • f)),by
    rw [replace_mul,Units.mul_inv,smul_neg,smul_smul,Units.mul_inv,one_smul,neg_add_cancel,replace_id],
    by rw [replace_mul,Units.inv_mul,add_neg_cancel,replace_id]⟩

theorem edit_mul (j : I) (d e : Pˣ) (f g : I → P) :
    edit j d f * edit j e g = edit j (d*e) (d.val • g + f) :=
  Units.ext (replace_mul _ _ _ _ _)

theorem edit_one (j : I) : edit j (1:Pˣ) 0 = 1 := Units.ext (replace_id _)

theorem scale_matrix (j : I) (d : Pˣ) :
    (edit j d 0).val = diagonal (fun i => if i = j then d.val else 1) := by
  ext i l
  change replaceRow j d.val 0 i l = _
  simp only [replaceRow,of_apply,diagonal_apply,Matrix.one_apply,Pi.zero_apply]
  split_ifs <;> grind

end ACSP.Sp.PlaneTest
