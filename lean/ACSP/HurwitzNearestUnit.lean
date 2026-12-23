import ACSP.HurwitzRemainingEdges

/-!
# A small bound for the middle coordinate

If b has least norm modulo the left multiples of c, put x = b c̄.
Testing the eight axial units bounds each absolute coordinate of x
by N(c)/2. Testing the sixteen half-integral units bounds their sum
by N(c). Hence N(b) ≤ N(c)/2.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

def HalfUnit (a b c d : Bool) : Q :=
  ⟨if a then 1/2 else -1/2,if b then 1/2 else -1/2,
   if c then 1/2 else -1/2,if d then 1/2 else -1/2⟩

theorem half_units : ∀ a b c d,
    test (HalfUnit a b c d) = true ∧ normSq (HalfUnit a b c d) = 1 := by decide +kernel

theorem nearest_pair {x c u : Q} (h : normSq x ≤ normSq (x + (-u)*c)) (n : normSq u = 1) :
    2 * (x*star c*star u).re ≤ normSq c := by
  rw [normSq_add,map_mul,normSq_neg,n,one_mul,star_mul,star_neg,← mul_assoc,
      mul_neg,Quaternion.re_neg] at h
  linarith

theorem nearest_abs {x c u : Q} (h : ∀ v ∈ order, normSq x ≤ normSq (x + v*c))
    (e : u ∈ order) (n : normSq u = 1) :
    |(x*star c*star u).re| ≤ normSq c / 2 := by
  have a := nearest_pair (h _ (order.neg_mem e)) n
  have b := nearest_pair (h _ (order.neg_mem (order.neg_mem e))) ((normSq_neg u).trans n)
  rw [star_neg,mul_neg,Quaternion.re_neg] at b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def positiveSign (a : ℚ) := decide (0 ≤ a)

theorem sign_abs (a : ℚ) :
    a * (if positiveSign a then 1/2 else -1/2) = |a|/2 := by
  simp only [positiveSign,decide_eq_true_eq]
  split
  · rw [abs_of_nonneg (by assumption)]; ring
  rw [abs_of_neg (by linarith)]; ring

theorem half_pair (x : Q) :
    2 * (x * star (HalfUnit (positiveSign x.re) (positiveSign x.imI)
      (positiveSign x.imJ) (positiveSign x.imK))).re =
      |x.re| + |x.imI| + |x.imJ| + |x.imK| := by
  simp only [HalfUnit,re_mul,re_star,imI_star,imJ_star,imK_star,mul_neg,sign_abs]
  ring

theorem nearest_sum {b c : Q} (h : ∀ v ∈ order, normSq b ≤ normSq (b + v*c)) :
    let x := b * star c
    |x.re| + |x.imI| + |x.imJ| + |x.imK| ≤ normSq c := by
  dsimp only
  rw [← half_pair]
  exact nearest_pair (h _ (order.neg_mem (integral_of_test (half_units _ _ _ _).1)))
    (half_units _ _ _ _).2

theorem nearest_norm {b c : Q} (hc : 0 < normSq c)
    (h : ∀ v ∈ order, normSq b ≤ normSq (b + v*c)) :
    normSq b ≤ normSq c / 2 := by
  let x := b * star c
  have a : |x.re| ≤ normSq c / 2 := by
    simpa [x] using nearest_abs h order.one_mem (map_one _)
  have u : |x.imI| ≤ normSq c / 2 := by
    simpa [x,i] using nearest_abs h (u := i) (integral_of_test (by decide +kernel)) (by decide +kernel)
  have v : |x.imJ| ≤ normSq c / 2 := by
    simpa [x,j] using nearest_abs h (u := j) (integral_of_test (by decide +kernel)) (by decide +kernel)
  have w : |x.imK| ≤ normSq c / 2 := by
    simpa [x,k] using nearest_abs h (u := k) (integral_of_test (by decide +kernel)) (by decide +kernel)
  have small (t : ℚ) (e : |t| ≤ normSq c / 2) : t^2 ≤ |t| * (normSq c / 2) := by
    simpa only [← sq,sq_abs] using mul_le_mul_of_nonneg_left e (abs_nonneg t)
  have sum : |x.re| + |x.imI| + |x.imJ| + |x.imK| ≤ normSq c := nearest_sum h
  have e : normSq x ≤ normSq c * (normSq c / 2) := by
    rw [normSq_def']
    linarith [small _ a,small _ u,small _ v,small _ w,
      mul_le_mul_of_nonneg_right sum (half_pos hc).le]
  rw [show x = b * star c by rfl,map_mul,normSq_star,mul_comm (normSq c)] at e
  exact le_of_mul_le_mul_right e hc


end
end ACSP.Hurwitz.Arithmetic
