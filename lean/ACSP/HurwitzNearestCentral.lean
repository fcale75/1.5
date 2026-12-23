import ACSP.HurwitzNearestUnit

/-!
# The central translation

For a shortest first coordinate under central translations, the
three imaginary coordinates of a c̄ are bounded by N(c)/2. Isotropy
and the previous horizontal reduction bound the real part by N(c)/4.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

def CentralMinimum (a c : Q) : Prop :=
  ∀ v ∈ order, v + star v = 0 → normSq a ≤ normSq (a + v*c)

theorem central_bound {a c u : Q} (h : CentralMinimum a c)
    (e : u ∈ order) (n : normSq u = 1) (p : u + star u = 0) :
    |(a*star c*star u).re| ≤ normSq c / 2 := by
  have q : -u + star (-u) = 0 := by rw [star_neg,← neg_add,p,neg_zero]
  have z := nearest_pair (h _ (order.neg_mem e) q) n
  have w := nearest_pair (h _ (order.neg_mem (order.neg_mem e))
    (by rw [neg_neg]; exact p)) ((normSq_neg u).trans n)
  rw [star_neg,mul_neg,Quaternion.re_neg] at w
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem real_top {a b c : Q} (h : star c*a + star b*b + star a*c = 0) :
    (a * star c).re = -normSq b / 2 := by
  rw [star_mul_self] at h
  have r := congrArg QuaternionAlgebra.re h
  simp only [re_add,re_coe,re_zero,re_mul,re_star,imI_star,imJ_star,imK_star] at r ⊢
  linarith

theorem central_norm {a b c : Q} (hc : 0 < normSq c)
    (h : CentralMinimum a c) (iso : star c*a + star b*b + star a*c = 0)
    (hb : normSq b ≤ normSq c / 2) : normSq a ≤ 13 * normSq c / 16 := by
  let x := a * star c
  have r : |x.re| ≤ normSq c / 4 := by
    rw [show x.re = -normSq b / 2 from real_top iso,abs_le]
    constructor <;> linarith [normSq_nonneg (a := b)]
  have u : |x.imI| ≤ normSq c / 2 := by
    simpa [x,i] using central_bound h (u := i) (integral_of_test (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  have v : |x.imJ| ≤ normSq c / 2 := by
    simpa [x,j] using central_bound h (u := j) (integral_of_test (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  have w : |x.imK| ≤ normSq c / 2 := by
    simpa [x,k] using central_bound h (u := k)
      (integral_of_test (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have bound {s t : ℚ} (e : |s| ≤ t) : s^2 ≤ t^2 :=
    sq_le_sq' (abs_le.mp e).1 (abs_le.mp e).2
  have f : normSq x ≤ 13 * normSq c / 16 * normSq c := by
    rw [normSq_def']
    linarith [bound r,bound u,bound v,bound w]
  rw [show x = a * star c by rfl,map_mul,normSq_star] at f
  exact le_of_mul_le_mul_right f hc


end
end ACSP.Hurwitz.Arithmetic
