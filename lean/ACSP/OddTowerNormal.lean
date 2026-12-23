import ACSP.OddTowerElimination

/-! # A single coordinate suffices for the stabilizer

Conjugating by permutations gives each individual rescaling.
Conjugating a doubling by a row addition gives, after removing the
doubling, the row addition itself or its inverse.
-/
namespace ACSP.Sp.PlaneTest
open Matrix
open scoped Matrix
variable {I P : Type*} [Fintype I] [DecidableEq I] [Field P]

def rowFixed (i : I) (A : GL I P) : Prop :=
  ∀ l, A.val i l = (1 : Matrix I I P) i l

theorem rowFixed_iff (i : I) (A : GL I P) :
    rowFixed i A ↔ A.valᵀ *ᵥ first i P = first i P := by
  unfold rowFixed first
  rw [funext_iff]
  simp only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply,
    Pi.single_apply,Matrix.one_apply,eq_comm]

def switch (j r : I) (P : Type*) [Field P] : GL I P := by
  let A : Matrix I I P := of fun a l => if Equiv.swap j r a = l then 1 else 0
  have sq : A * A = 1 := by
    ext a l
    simp only [Matrix.mul_apply,A,of_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,↓reduceIte,Equiv.swap_apply_self,Matrix.one_apply]
  exact ⟨A,A,sq,sq⟩

theorem switch_fixed {i j r : I} (hj : i ≠ j) (hr : i ≠ r) :
    rowFixed i (switch j r P) := by
  intro l
  change (if Equiv.swap j r i = l then (1:P) else 0) = _
  rw [Equiv.swap_apply_of_ne_of_ne hj hr,Matrix.one_apply]

theorem switch_scale (j r : I) (d : Pˣ) :
    switch j r P * edit r d 0 = edit j d 0 * switch j r P := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,scale_matrix,scale_matrix]
  ext a b
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  change (if Equiv.swap j r a = b then (1:P) else 0) * _ =
    _ * (if Equiv.swap j r a = b then (1:P) else 0)
  by_cases h : Equiv.swap j r a = b
  · subst b
    have e : Equiv.swap j r a = r ↔ a = j := by
      exact (Equiv.swap j r).injective.eq_iff' (Equiv.swap_apply_left j r)
    simp [e]
  simp [h]

variable [NeZero (2:P)] {i r : I}

theorem generate_fixed (H : Subgroup (GL I P)) (hr : i ≠ r)
    (scale : ∀ d : Pˣ, edit r d 0 ∈ H)
    (normal : ∀ A B C : GL I P, rowFixed i A → B ∈ H → A * B = C * A → C ∈ H)
    (M : GL I P) (hM : rowFixed i M) : M ∈ H := by
  have scales (j : I) (hj : i ≠ j) (d : Pˣ) : edit j d 0 ∈ H :=
    normal _ _ _ (switch_fixed hj hr) (scale d) (switch_scale j r d)
  apply generated_by_edits H (Finset.univ.erase i) _ M
  · intro l hl
    have e : l = i := by simpa using hl
    subst l
    exact hM
  intro j hj d f
  have ne := (Finset.mem_erase.mp hj).1.symm
  let two : Pˣ := Units.mk0 2 (NeZero.ne _)
  have e : edit j 1 (-f) * edit j two 0 = (edit j 1 f * edit j two 0) * edit j 1 (-f) := by
    rw [edit_mul,edit_mul,edit_mul]
    simp [two,smul_neg,two_smul]
  have c := normal _ _ _ (show rowFixed i (edit j 1 (-f)) from other_row _ _ _ ne)
    (scales _ ne two) e
  have one : edit j 1 f ∈ H := by simpa using H.mul_mem c (H.inv_mem (scales _ ne two))
  simpa [edit_mul] using H.mul_mem one (scales _ ne d)

end ACSP.Sp.PlaneTest
