import ACSP.HurwitzIntegerBall

/-!
# The middle entry of the third vertex has norm below twelve

Write n for the largest side level, T for the next, H for the
smallest. Put B = N(b), Y = N(y) for the middle entries. In the
identity 2r + nY + BT = 2s one has r ≥ −2n and
2s ≤ (2/5)nY + (5/2)BT. The latter is the weighted square bound.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem weighted_square {s u v : ℚ} (hu : 0 < u) (h : s^2 ≤ u*v) :
    2*s ≤ 2/5*u + 5/2*v := by
  apply le_of_mul_le_mul_left _ hu
  linarith only [sq_nonneg (5*s-2*u),h]

theorem cone_bound {n B T H Y r s : ℚ} (hn : EdgeNorms n B) (ht : 0 < T)
    (k : T ≤ n) (e : H ≤ T) (a : r^2 ≤ n*H*T) (b : s^2 ≤ n*(B*Y)*T)
    (c : 2*r + n*Y + B*T = 2*s) : Y < 12 := by
  have hp : 0 < n := lt_of_lt_of_le ht k
  have j : n ≤ 4 ∧ B ≤ 2 := by
    rcases hn with h | h | h | h | h <;> obtain ⟨rfl,rfl⟩ := h <;> constructor <;> norm_num
  have m : B*T ≤ 2*n := by
    linarith only [mul_le_mul_of_nonneg_right j.2 ht.le,k]
  have f : r^2 ≤ n*n*4 := a.trans (calc
    n*H*T ≤ n*n*T := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (e.trans k) hp.le) ht.le
    _ ≤ n*n*4 := mul_le_mul_of_nonneg_left (k.trans j.1) (mul_self_nonneg _))
  have g : -2*n ≤ r := by
    by_contra! d
    have z : 0 < (-2*n-r)*(2*n-r) := mul_pos (by linarith) (by linarith)
    linarith
  by_contra! y
  have w := weighted_square (u := n*Y) (v := B*T) (mul_pos hp (by linarith))
    (by linarith only [b] : s^2 ≤ n*Y*(B*T))
  linarith only [w,g,m,c,hp,mul_le_mul_of_nonneg_left y hp.le]

theorem middle_below_twelve (t : Fin 8) (g : Linear) (a : 0 < depth g)
    (b : depth g ≤ depth (exampleLift t))
    (c : level (point (exampleLift t)) (point g) ≤ depth g) :
    normSq (mat g 1 0) < 12 := by
  rw [inner_level] at c
  obtain ⟨r,s,hr,hs,f⟩ := inner_bound (top_real (exampleLift t)) (top_real g)
  exact cone_bound (sample_norms t) a b c hr hs f


end
end ACSP.Hurwitz.Arithmetic
