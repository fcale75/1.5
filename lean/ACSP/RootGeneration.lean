import ACSP.ExpandRoot

/-! # The two sets of elementary matrices meeting a chosen axis generate SL -/
namespace ACSP.SplitSL
open Matrix Matrix.SpecialLinearGroup
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [Field P] {i j k : I}

theorem third_root (S : Subgroup (SpecialLinearGroup I P)) (ik : i ≠ k) (kj : k ≠ j)
    (ij : i ≠ j) (a : P) (ha : SpecialLinearGroup.transvection ik a ∈ S)
    (hb : SpecialLinearGroup.transvection kj 1 ∈ S) :
    SpecialLinearGroup.transvection ij a ∈ S := by
  let A := SpecialLinearGroup.transvection ik a
  let B := SpecialLinearGroup.transvection kj (1 : P)
  have e : A * B = SpecialLinearGroup.transvection ij a * (B * A) := by
    apply Subtype.ext
    simp only [A,B,coe_mul,transvection_coe,Matrix.mul_add,Matrix.add_mul,
      one_mul,mul_one,single_mul_single_same,single_mul_single_of_ne _ _ _ _ ij.symm,
      single_mul_single_of_ne _ _ _ _ kj.symm,mul_zero]
    abel
  have e' := (eq_mul_inv_iff_mul_eq.mpr e.symm)
  rw [e']
  exact mul_mem (mul_mem ha hb) (inv_mem (mul_mem hb ha))

theorem through_axis [Nontrivial I] (S : Subgroup (SpecialLinearGroup I P)) (k : I)
    (roots : ∀ i j : I, ∀ ne : i ≠ j, i = k ∨ j = k →
      ∀ a : P, SpecialLinearGroup.transvection ne a ∈ S) : S = ⊤ := by
  have tr {i j : I} (ne : i ≠ j) (a : P) : SpecialLinearGroup.transvection ne a ∈ S := by
    by_cases ik : i = k
    · exact roots i j ne (.inl ik) a
    by_cases jk : j = k
    · exact roots i j ne (.inr jk) a
    exact third_root S ik (Ne.symm jk) ne a (roots _ _ ik (.inr rfl) a) (roots _ _ _ (.inl rfl) 1)
  have inW {i j : I} (ne : i ≠ j) (a : P) : w ne a ∈ S :=
    mul_mem (mul_mem (tr _ _) (tr _ _)) (tr _ _)
  apply top_unique
  intro g _
  apply diagonal_transvection_induction' _ g
  · intro i j h a ha
    rw [diag_eq h ha]
    exact mul_mem (inW _ _) (inv_mem (inW _ _))
  · exact fun _ _ => tr
  · exact fun _ _ => mul_mem

end
end ACSP.SplitSL
