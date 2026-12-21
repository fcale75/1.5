import ACSP.RealQuaternionNorm

/-! # Unit vectors for a real positive definite diagonal -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel TwoCharts Module Topology
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [FiniteDimensional ℝ D] (B : QuaternionModel ℝ D)
    (ha : B.a < 0) (hb : B.b < 0)
variable [ContinuousStar D] {I : Type} [Fintype I]

def normForm (B : QuaternionModel ℝ D) (ha : B.a < 0) (hb : B.b < 0) : PositiveForm D where
  q := norm B
  ct := norm_continuous B
  pos := norm_positive B ha hb
  scale := norm_scale B

theorem units_simply (ha : B.a < 0) (hb : B.b < 0) :
    SimplyConnectedSpace (normForm B ha hb).level :=
  (normForm B ha hb).simply (by rw [dimension B]; decide)

variable (a : I → ℝ)

def lengthSq (x : I → D) : ℝ := ∑ i, a i * norm B (x i)

theorem length_ct : Continuous (lengthSq B a) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    ((norm_continuous B).comp (continuous_apply i))

omit [ContinuousStar D] [FiniteDimensional ℝ D] in
include ha hb in
theorem length_pos (pos : ∀ i, 0 < a i) (x : I → D) (ne : x ≠ 0) : 0 < lengthSq B a x := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  exact Finset.sum_pos' (fun j _ => mul_nonneg (pos j).le (norm_nonnegative B ha hb _))
    ⟨i,Finset.mem_univ _,mul_pos (pos i) (norm_positive B ha hb _ h)⟩

def diagonalForm (B : QuaternionModel ℝ D) (ha : B.a < 0) (hb : B.b < 0)
    (a : I → ℝ) (pos : ∀ i, 0 < a i) : PositiveForm (I → D) where
  q := lengthSq B a
  ct := length_ct B a
  pos := length_pos B ha hb a pos
  scale t x := by
    simp only [lengthSq,Pi.smul_apply,norm_scale,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem vectors_simply [Nonempty I] (pos : ∀ i, 0 < a i) :
    SimplyConnectedSpace (diagonalForm B ha hb a pos).level := by
  apply PositiveForm.simply
  rw [finrank_pi_fintype]
  simp only [dimension B,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have := Fintype.card_pos (α := I)
  omega

omit [ContinuousStar D] [FiniteDimensional ℝ D] in
theorem diagonal_scalar (d : I → ℝˣ) (x : I → D) :
    algebraMap ℝ D (lengthSq B (fun i => (d i).val) x) = (B.hermitian d).h x x := by
  rw [lengthSq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,norm_scalar,← mul_assoc,Algebra.commutes]

end
end ACSP.Arithmetic.RealIsometries
