import ACSP.OddTowerRowEdit

/-! # Row reduction with one prescribed row

To put row j in its final form, use row j of the inverse as the
coefficients. If the diagonal entry vanishes, the inverse identity
produces a second unsettled row in which to make a preliminary change.
-/
namespace ACSP.Sp.PlaneTest
open Matrix
open scoped Matrix

variable {I P : Type*} [Fintype I] [DecidableEq I] [Field P]

def Settled (A : GL I P) (s : Finset I) : Prop :=
  ∀ i, i ∉ s → ∀ l, A.val i l = (1 : Matrix I I P) i l

theorem pivot_edit (H : Subgroup (GL I P)) (s : Finset I)
    (j : I) (ed : ∀ i ∈ insert j s, ∀ d f, edit i d f ∈ H)
    (A : GL I P) (good : Settled A (insert j s)) :
    ∃ B ∈ H, Settled (B*A) (insert j s) ∧ ((B*A)⁻¹).val j j ≠ 0 := by
  by_cases h : (A⁻¹).val j j = 0
  · have nz : ∃ k, (A⁻¹).val j k * A.val k j ≠ 0 := by
      by_contra! z
      have e := congrArg (fun M : Matrix I I P => M j j) A.inv_mul
      change ((A⁻¹).val * A.val) j j = (1 : Matrix I I P) j j at e
      rw [Matrix.mul_apply,Finset.sum_eq_zero (fun k _ => z k),Matrix.one_apply_eq] at e
      exact zero_ne_one e
    obtain ⟨k,hk⟩ := nz
    have ne : k ≠ j := by rintro rfl; exact hk (by rw [h,zero_mul])
    have mem : k ∈ insert j s := by
      by_contra hn
      exact hk (by simp [good k hn,ne])
    let B : GL I P := shift ne 1
    have hb : B = edit k 1 (Pi.single j 1) := by
      apply Units.ext
      change 1 + single k j (1:P) = replaceRow k 1 (Pi.single j 1)
      ext a b
      simp only [replaceRow,of_apply,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,
        Pi.single_apply]
      split_ifs <;> grind
    refine ⟨B,by rw [hb]; exact ed k mem _ _,?_,?_⟩
    · intro i hi l
      rw [hb,Units.val_mul]
      exact (other_product k (1:P) (Pi.single j 1) (fun e : i = k => hi (e.symm ▸ mem)) _ _).trans (good i hi l)
    rw [_root_.mul_inv_rev,Units.val_mul]
    change ((A⁻¹).val * (1 - single k j (1:P))) j j ≠ 0
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,h,zero_sub,neg_ne_zero]
    rw [Matrix.mul_apply]
    simpa only [Matrix.single_apply, and_true,ite_true, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ] using (left_ne_zero_of_mul hk)
  exact ⟨1,H.one_mem,by simpa using good,by simpa using h⟩

theorem generated_by_edits (H : Subgroup (GL I P)) (s : Finset I)
    (ed : ∀ i ∈ s, ∀ d f, edit i d f ∈ H)
    (A : GL I P) (good : Settled A s) : A ∈ H := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have e : A = 1 := Units.ext (Matrix.ext fun i => good i (by simp))
    exact e.symm ▸ H.one_mem
  | @insert j s hj ih =>
    obtain ⟨B,hB,g,piv⟩ := pivot_edit H s j ed A good
    let M := B*A
    let C := edit j (Units.mk0 _ piv) ((M⁻¹).val j)
    have hc : C ∈ H := ed j (by simp) _ _
    have ready : Settled (C*M) s := by
      intro i hi l
      rw [Units.val_mul]
      by_cases eq : i = j
      · subst i
        have r (k : I) : C.val j k = (M⁻¹).val j k := by
          change replaceRow j ((M⁻¹).val j j) ((M⁻¹).val j) j k = _
          by_cases e : k = j <;> simp [replaceRow,e]
        rw [Matrix.mul_apply]
        simp_rw [r]
        rw [← Matrix.mul_apply,Units.inv_mul]
      exact (other_product _ _ _ eq _ _).trans (g i (by simp [eq,hi]) l)
    have mem := ih (fun i hi => ed i (Finset.mem_insert_of_mem hi)) _ ready
    have hm : M ∈ H := by simpa using H.mul_mem (H.inv_mem hc) mem
    simpa [M] using H.mul_mem (H.inv_mem hB) hm

end ACSP.Sp.PlaneTest
