import ACSP.RationalQuaternionNorm

/-! # Reduction of a positive unimodular ternary lattice -/
namespace ACSP.Ternary
open Matrix
noncomputable section
variable {a b c r s t : ℤ}


/-- Replacing the third vector by itself plus or minus the other two
cannot decrease its length. When rst is negative choose the two signs
so that all three mixed terms are negative. -/
theorem sum_bound (neg : r*s*t < 0)
    (h : ∀ i j : ℤ, 0 ≤ a*i^2 + b*j^2 + 2*(i*j*r + i*s + j*t)) :
    2*(|r|+|s|+|t|) ≤ a+b := by
  have pp := h 1 1
  have pm := h 1 (-1)
  have mp := h (-1) 1
  have mm := h (-1) (-1)
  norm_num at pp pm mp mm
  rcases le_total 0 r with hr|hr <;>
    rcases le_total 0 s with hs|hs <;>
      rcases le_total 0 t with ht|ht
  · exact (neg.not_ge (by positivity)).elim
  · rw [abs_of_nonneg hr,abs_of_nonneg hs,abs_of_nonpos ht]
    linarith
  · rw [abs_of_nonneg hr,abs_of_nonpos hs,abs_of_nonneg ht]
    linarith
  · exact (neg.not_ge (by rw [mul_assoc]; exact mul_nonneg hr (mul_nonneg_of_nonpos_of_nonpos hs ht))).elim
  · rw [abs_of_nonpos hr,abs_of_nonneg hs,abs_of_nonneg ht]
    linarith
  · exact (neg.not_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hr hs) ht)).elim
  · exact (neg.not_ge (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hr hs) ht)).elim
  · rw [abs_of_nonpos hr,abs_of_nonpos hs,abs_of_nonpos ht]
    linarith

/-- Four times the determinant of a reduced ternary Gram matrix
bounds the product of its diagonal entries. -/
theorem determinant_bound (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (hr : 2*|r| ≤ a) (hs : 2*|s| ≤ a) (ht : 2*|t| ≤ b)
    (h : ∀ i j : ℤ, 0 ≤ a*i^2 + b*j^2 + 2*(i*j*r + i*s + j*t)) :
    a*b*c ≤ 4*(a*b*c + 2*r*s*t - a*t^2 - b*s^2 - c*r^2) := by
  have pb := pa.trans_le ab
  have pc := pb.trans_le bc
  have br : 4*c*r^2 ≤ 2*a*c*|r| := by
    nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ c*|r| by positivity),
      congrArg (fun x => c*x) (sq_abs r)]
  have bs : 4*b*s^2 ≤ 2*a*b*|s| := by
    nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ b*|s| by positivity),
      congrArg (fun x => b*x) (sq_abs s)]
  have bt : 4*a*t^2 ≤ 2*a*b*|t| := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ a*|t| by positivity),
      congrArg (fun x => a*x) (sq_abs t)]
  by_cases neg : r*s*t < 0
  · have sum := mul_le_mul_of_nonneg_right (sum_bound neg h) (show 0 ≤ a*c by positivity)
    have tri : (2*|r|)*(2*|s|)*(2*|t|) ≤ a*c*b := by
      gcongr
      exact hs.trans (ab.trans bc)
    have prod : |r| * |s| * |t| = -(r*s*t) := by rw [← abs_mul,← abs_mul,abs_of_neg neg]
    nlinarith only [br,bs,bt,sum,tri,prod,
      mul_le_mul_of_nonneg_left bc (show 0 ≤ a*|s| by positivity),
      mul_le_mul_of_nonneg_left bc (show 0 ≤ a*|t| by positivity),
      mul_le_mul_of_nonneg_right ab (show 0 ≤ a*c by positivity)]
  nlinarith only [br,bs,bt,le_of_not_gt neg,
    mul_le_mul_of_nonneg_right (hr.trans ab) (show 0 ≤ a*c by positivity),
    mul_le_mul_of_nonneg_right (hs.trans (ab.trans bc)) (show 0 ≤ a*b by positivity),
    mul_le_mul_of_nonneg_right (ht.trans bc) (show 0 ≤ a*b by positivity)]


theorem reduced_one (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (hr : 2*|r| ≤ a) (hs : 2*|s| ≤ a) (ht : 2*|t| ≤ b)
    (h : ∀ i j : ℤ, 0 ≤ a*i^2 + b*j^2 + 2*(i*j*r + i*s + j*t))
    (det : a*b*c + 2*r*s*t - a*t^2 - b*s^2 - c*r^2 = 1) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  have bound := determinant_bound pa ab bc hr hs ht h
  rw [det] at bound
  have pb := pa.trans_le ab
  have pc := pb.trans_le bc
  have ea : a = 1 := by
    by_contra bad
    have two : 2 ≤ a := by omega
    have : (2:ℤ)*2*2 ≤ a*b*c :=
      mul_le_mul (mul_le_mul two (two.trans ab) (by decide) pa.le)
        (two.trans (ab.trans bc)) (by decide) (by positivity)
    omega
  subst a
  have er : r = 0 := by rw [abs_eq_max_neg] at hr; omega
  have es : s = 0 := by rw [abs_eq_max_neg] at hs; omega
  subst r s
  have et : 4*t^2 ≤ b^2 := by
    have le := pow_le_pow_left₀ (by positivity : 0 ≤ 2*|t|) ht 2
    rwa [mul_pow,sq_abs,show (2:ℤ)^2 = 4 by rfl] at le
  have eb : b = 1 := by
    by_contra bad
    have high : 2 ≤ b := by omega
    nlinarith [mul_le_mul_of_nonneg_left bc pb.le]
  subst b
  have ez : t = 0 := by rw [abs_eq_max_neg] at ht; omega
  subst t
  simpa using det

end
end ACSP.Ternary
