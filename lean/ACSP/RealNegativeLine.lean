import ACSP.RealQuaternionNorm

/-! # The perpendicular of a negative quaternionic line

Cancel the distinguished coordinate of x by subtracting a multiple of y.
If x is perpendicular to y, this only decreases its value under the form. -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel Module

variable {D I : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [Fintype I] (B : QuaternionModel ℝ D) (d : I → ℝˣ)

def value (x : I → D) : ℝ := ∑ i, (d i).val * norm B (x i)

theorem value_scalar (x : I → D) :
    algebraMap ℝ D (value B d x) = (B.hermitian d).h x x := by
  rw [value,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,norm_scalar,← mul_assoc,Algebra.commutes]

theorem value_continuous [FiniteDimensional ℝ D] [ContinuousStar D] :
    Continuous (value B d) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((norm_continuous B).comp (continuous_apply i))

variable [Nontrivial D]

theorem value_axis [DecidableEq I] (i : I) :
    value B d (Pi.basisFun D I i) = (d i).val := by
  apply (algebraMap ℝ D).injective
  rw [value_scalar,gram_eq]
  simp [gramMatrix]

theorem value_shift (x y : I → D) (orth : (B.hermitian d).h x y = 0) (c : D) :
    value B d (x - c • y) = value B d x + norm B c * value B d y := by
  let H := B.hermitian d
  have back : H.h y x = 0 := by rw [H.symm x,show H.h x y = 0 from orth,star_zero]
  apply (algebraMap ℝ D).injective
  rw [value_scalar,map_add,map_mul,value_scalar,H.sub_left,H.sub_right,H.sub_right,
    H.mul_right,H.mul,H.mul,H.mul_right,orth,back,zero_mul,mul_zero,sub_zero,zero_sub,
    sub_neg_eq_add,norm_scalar,mul_assoc c (star c),← Algebra.commutes,value_scalar]

variable (ha : B.a < 0) (hb : B.b < 0)
include ha hb
omit [Nontrivial D] in
theorem value_pos (x : I → D) (ne : x ≠ 0) (pos : ∀ i, x i ≠ 0 → 0 < (d i).val) :
    0 < value B d x := by
  have good (i) (h : x i ≠ 0) := mul_pos (pos i h) (norm_positive B ha hb (x i) h)
  apply Finset.sum_pos'
  · intro i _
    by_cases e : x i = 0
    · simp [e,norm_zero]
    exact (good i e).le
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  exact ⟨i,Finset.mem_univ i,good i h⟩

omit [Nontrivial D] in
theorem value_nonneg (i : I) (pos : ∀ j, j ≠ i → 0 < (d j).val)
    (x : I → D) (zero : x i = 0) : 0 ≤ value B d x := by
  by_cases h : x = 0
  · simp [h,value,norm_zero]
  exact (value_pos B d ha hb x h (fun j n => pos j (fun e => n (e.symm ▸ zero)))).le

theorem perp_positive (i : I) (pos : ∀ j, j ≠ i → 0 < (d j).val)
    (x y : I → D) (nx : x ≠ 0) (neg : value B d y < 0)
    (orth : (B.hermitian d).h x y = 0) : 0 < value B d x := by
  have ny : y i ≠ 0 := fun eq => neg.not_ge (value_nonneg B d ha hb i pos y eq)
  by_cases eq : x i = 0
  · exact value_pos B d ha hb x nx (fun j n => pos j (fun e => n (e.symm ▸ eq)))
  let c := x i * (algebraMap ℝ D (norm B (y i))⁻¹ * star (y i))
  have cancel : c * y i = x i := by
    dsimp [c]
    rw [mul_assoc,mul_assoc,← (B.comm (y i)).eq,← norm_scalar,← map_mul,
      inv_mul_cancel₀ (norm_positive B ha hb _ ny).ne',map_one,mul_one]
  have nc : c ≠ 0 := by
    intro h
    rw [h,zero_mul] at cancel
    exact eq cancel.symm
  have h := value_nonneg B d ha hb i pos (x - c • y) (sub_eq_zero.mpr cancel.symm)
  rw [value_shift B d x y orth] at h
  exact lt_of_le_of_lt h (add_lt_of_neg_right _
    (mul_neg_of_pos_of_neg (norm_positive B ha hb _ nc) neg))

end
end ACSP.Arithmetic.RealIsometries
