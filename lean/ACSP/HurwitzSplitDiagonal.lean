import ACSP.SplitIsometry

/-! # Recovering the two diagonal entries over one quaternionic coordinate -/
namespace ACSP.Hermitian.QuaternionModel
open Sp SplitUnitary Matrix Module
noncomputable section
variable {I P D : Type} [Field P] [Ring D] [StarRing D] [Algebra P D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel P D)
    (d : I → Pˣ) (δ : D ≃ₐ[P] Two P) (adj : ∀ x, δ (star x) = adjugate (δ x))
local notation "R₀" => B.standardRows d δ adj
local notation "e₀" => Pi.basisFun D I

theorem split_basis_left (i : I) : (R₀).rows (e₀ i) 0 = Pi.single (.inl i) 1 := by
  funext j
  change row δ.toRingEquiv (Pi.basisFun D I) (gramMatrix d) (e₀ i) 0 j = _
  cases j with
  | inl j =>
    rw [row_left]
    by_cases h : j = i
    · subst j
      simp
    simp [h]
  | inr j =>
    rw [row_right]
    by_cases h : j = i
    · subst j
      simp
    simp [h]

theorem split_basis_right (i : I) :
    (R₀).rows (e₀ i) 1 = (d i).val • Pi.single (.inr i) 1 := by
  funext j
  change row δ.toRingEquiv (Pi.basisFun D I) (gramMatrix d) (e₀ i) 1 j = _
  cases j with
  | inl j =>
    rw [row_left]
    by_cases h : j = i
    · subst j
      simp
    simp [h]
  | inr j =>
    rw [row_right]
    by_cases h : j = i
    · subst j
      simp
    simp [h]

theorem split_diagonal (g : GroupSp I P) (i : I) :
    g.val (.inl i) (.inl i) + g.val (.inr i) (.inr i) =
      (δ (((R₀).equiv g).val (e₀ i) i)).trace := by
  have l := B.split_left d δ adj g (e₀ i) 0 i
  have r := B.split_right d δ adj g (e₀ i) 1 i
  rw [split_basis_left,act,mulVec_single_one] at l
  rw [split_basis_right,act,mulVec_smul,mulVec_single_one,Pi.smul_apply,smul_eq_mul] at r
  have t := mul_left_cancel₀ (d i).ne_zero r
  rw [trace,Fin.sum_univ_two,diag_apply,diag_apply,l,t]
  rfl

theorem split_row_trace (g : GroupSp I P) :
    g.val.trace = ∑ i, (δ (ACSP.Arithmetic.LocalIsometry.rows
      (ACSP.Arithmetic.LocalIsometry.splitEquiv B d δ adj g) i i)).trace := by
  rw [trace,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => B.split_diagonal d δ adj g i

end
end ACSP.Hermitian.QuaternionModel
