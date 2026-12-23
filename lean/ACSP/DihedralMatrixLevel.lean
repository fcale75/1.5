import ACSP.LocalStabilizer

/-! # The condition that the entries of half the difference from the identity are integral -/
namespace ACSP.Hermitian.Orders.MatrixLevel
open Matrix
noncomputable section
variable {X I : Type} [Ring X] [DecidableEq I] (R : Subring X) (a : X)
    (ha : a + a = 1) {M N : Matrix I I X}

def congruent (M : Matrix I I X) : Prop :=
  ∀ i j, a * (M - 1) i j ∈ R

theorem identity_entry (i j : I) : (1 : Matrix I I X) i j ∈ R := by
  rw [Matrix.one_apply]
  split
  · exact R.one_mem
  · exact R.zero_mem

include ha in
theorem integral (h : congruent R a M) (i j : I) : M i j ∈ R := by
  have e : M i j = a * (M - 1) i j + a * (M - 1) i j + (1 : Matrix I I X) i j := by
    rw [← add_mul,ha,one_mul,Matrix.sub_apply,sub_add_cancel]
  rw [e]
  exact R.add_mem (R.add_mem (h i j) (h i j)) (identity_entry R i j)

include ha in
theorem odd (unit : a ∈ R) :
    congruent R a M ↔ ∀ i j, M i j ∈ R := by
  refine ⟨integral R a ha,fun h i j => ?_⟩
  exact R.mul_mem unit (R.sub_mem (h i j) (identity_entry R i j))

variable [Fintype I]

include ha in
theorem product (h : congruent R a M) (k : congruent R a N) :
    congruent R a (M * N) := by
  intro i j
  rw [show M * N - 1 = (M - 1) * N + (N - 1) by rw [sub_mul,one_mul]; abel,
    Matrix.add_apply,mul_add,Matrix.mul_apply,Finset.mul_sum]
  refine R.add_mem (R.sum_mem fun l _ => ?_) (k i j)
  rw [← mul_assoc]
  exact R.mul_mem (h i l) (integral R a ha k l j)

variable {G : Type} [Group G] (π : G →* Matrix I I X)

def subgroup (ha : a + a = 1) : Subgroup G where
  carrier := {g | congruent R a (π g) ∧ congruent R a (π g⁻¹)}
  one_mem' := by simp [congruent]
  mul_mem' := by
    intro g h hg hh
    change congruent R a (π (g*h)) ∧ congruent R a (π (g*h)⁻¹)
    rw [_root_.mul_inv_rev,map_mul,map_mul]
    exact ⟨product R a ha hg.1 hh.1,product R a ha hh.2 hg.2⟩
  inv_mem' := by
    intro g hg
    exact ⟨hg.2,by rw [inv_inv]; exact hg.1⟩

end
end ACSP.Hermitian.Orders.MatrixLevel
