import ACSP.HurwitzEdgeOrbits

/-!
# The inner product and a bound for a third column

Write (a,b,c), (x,y,t) for two first columns of isometries and
η for their inner product. The square of each real part is at most
the norm. The identity below bounds y without any division.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

def inner (a b c x y t : Q) := star c*x + star b*y + star a*t

theorem lower_pair (g h : Linear) :
    mat (g⁻¹*h) 2 0 = inner (mat g 0 0) (mat g 1 0) (mat g 2 0)
      (mat h 0 0) (mat h 1 0) (mat h 2 0) := by
  rw [mat_mul,mat_inv]
  simp only [adj,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply]
  simp [J,inner,add_assoc]

theorem inner_level (g h : Linear) :
    level (point g) (point h) = normSq (inner (mat g 0 0) (mat g 1 0) (mat g 2 0)
      (mat h 0 0) (mat h 1 0) (mat h 2 0)) := by
  rw [level_point,depth,lower_pair]

theorem top_real (g : Linear) :
    (mat g 0 0 * star (mat g 2 0)).re = -normSq (mat g 1 0) / 2 :=
  real_top (b := mat g 1 0) ((pairing g 0 0).trans (by rfl))

theorem real_sq (q : Q) : q.re ^ 2 ≤ normSq q := by
  rw [normSq_def']
  linarith [sq_nonneg q.imI,sq_nonneg q.imJ,sq_nonneg q.imK]

theorem real_outer (a c : Q) : (c*star a).re = (a*star c).re := by
  rw [← re_star (c*star a),star_mul,star_star]

theorem solve_top (a b c x y t : Q) :
    c * (inner a b c x y t - star b*y - star a*t) = ((normSq c : ℚ) : Q) * x := by
  rw [inner,add_right_comm,add_sub_cancel_right,add_sub_cancel_right,← mul_assoc,self_mul_star]
  rfl

theorem inner_real {a b c x y t : Q}
    (e : (a * star c).re = -normSq b / 2) (f : (x * star t).re = -normSq y / 2) :
    2 * (c * inner a b c x y t * star t).re + normSq c * normSq y + normSq b * normSq t =
      2 * (c * (star b*y) * star t).re := by
  have m : c * (star c*x) * star t = ((normSq c : ℚ) : Q) * (x * star t) := by
    rw [← mul_assoc c,self_mul_star,mul_assoc]
    rfl
  have n : c * (star a*t) * star t = (c * star a) * ((normSq t : ℚ) : Q) := by
    rw [← mul_assoc c,mul_assoc,self_mul_star]
    rfl
  rw [inner,mul_add,mul_add,add_mul,add_mul,m,n,re_add,re_add]
  have first (r : ℚ) (q : Q) : ((r : Q) * q).re = r * q.re := by simp
  have last (r : ℚ) (q : Q) : (q * (r : Q)).re = q.re * r := by simp
  rw [first,last,f,real_outer a c,e]
  ring

theorem inner_bound {a b c x y t : Q}
    (e : (a * star c).re = -normSq b / 2) (f : (x * star t).re = -normSq y / 2) :
    ∃ r s : ℚ, r^2 ≤ normSq c * normSq (inner a b c x y t) * normSq t ∧
      s^2 ≤ normSq c * (normSq b * normSq y) * normSq t ∧
      2*r + normSq c * normSq y + normSq b * normSq t = 2*s := by
  refine ⟨_,_,?_,?_,inner_real e f⟩
  · simpa only [map_mul,normSq_star] using real_sq (c * inner a b c x y t * star t)
  simpa only [map_mul,normSq_star] using real_sq (c * (star b*y) * star t)


end
end ACSP.Hurwitz.Arithmetic
