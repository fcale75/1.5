import ACSP.HurwitzColumnProfiles

/-!
# Passing from inequalities in the Hamilton algebra to the table

Twice each coordinate of a Hurwitz integer is an integer. The
sum-of-squares test uses the real coordinate prescribed by isotropy.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem delta_index {x n : ℤ} (h : |(x : ℚ) / 2| ≤ (n : ℚ) / 2) (k : n ≤ 4) :
    ∃ r, delta r = x ∧ |delta r| ≤ n := by
  have b : |(x : ℚ)| ≤ (n : ℚ) := by
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have e : |x| ≤ n := by exact_mod_cast b
  obtain ⟨l,u⟩ := abs_le.mp e
  let r : Fin 9 := ⟨(x+4).toNat,by omega⟩
  have a : delta r = x := by simp only [delta,r]; omega
  exact ⟨r,a,a.symm ▸ e⟩

theorem table_applies {A B n : ℤ} (q : Q) (hq : q ∈ order)
    (hn : 2 ≤ n) (hn' : n ≤ 4) (ha : 1 ≤ A) (ha' : A < n)
    (hb : 0 ≤ B) (hb' : 2*B ≤ n) (len : normSq q = (n:ℚ)*A)
    (r : q.re = -(B:ℚ)/2) (u : |q.imI| ≤ (n:ℚ)/2)
    (v : |q.imJ| ≤ (n:ℚ)/2) (w : |q.imK| ≤ (n:ℚ)/2) :
    Listed A B q := by
  obtain ⟨a,b,c,d,rfl⟩ := hq
  have e : coord a b c d = halves (-B) (2*b+d) (2*c+d) d := by
    apply Quaternion.ext
    · simpa only [halves,Int.cast_neg] using r
    all_goals simp [halves,coord] <;> ring
  rw [e] at len u v w ⊢
  generalize 2*b+d = x, 2*c+d = y at len u v w ⊢
  obtain ⟨i,ei,hi⟩ := delta_index (x := x) u hn'
  obtain ⟨j,ej,hj⟩ := delta_index (x := y) v hn'
  obtain ⟨k,ek,hk⟩ := delta_index (x := d) w hn'
  have eq : B^2 + x^2 + y^2 + d^2 = 4*n*A := by
    simp only [normSq_def',halves,Int.cast_neg] at len
    have f : (B:ℚ)^2 + (x:ℚ)^2 + (y:ℚ)^2 + (d:ℚ)^2 = 4*(n:ℚ)*A := by linarith
    exact_mod_cast f
  let t : Fin 3 := ⟨B.toNat,by omega⟩
  have ht : (t.val:ℤ) = B := Int.toNat_of_nonneg hb
  rw [← ei,← ej,← ek,← ht] at eq ⊢
  exact all_tables hn hn' ha ha' t i j k (by rw [ht]; exact hb') hi hj hk eq

theorem column_listed {a b c : Q} (ia : a ∈ order) (ib : b ∈ order) (ic : c ∈ order)
    (iso : star c*a + star b*b + star a*c = 0)
    (hn : 1 < normSq c) (hn' : normSq c ≤ 4)
    (ha : a ≠ 0) (hb : normSq b ≤ normSq c / 2) (h : CentralMinimum a c) :
    ∃ A B : ℤ, normSq a = A ∧ normSq b = B ∧ Listed A B (c * star a) := by
  obtain ⟨A,eA⟩ := integral_norm ia
  obtain ⟨B,eB⟩ := integral_norm ib
  obtain ⟨n,en⟩ := integral_norm ic
  have a0 : 0 < normSq a := lt_of_le_of_ne normSq_nonneg (Ne.symm (mt normSq_eq_zero.mp ha))
  have a1 := central_norm (by linarith : 0 < normSq c) h iso hb
  have l : 1 < n := by exact_mod_cast (show (1:ℚ) < n by linarith)
  have m : n ≤ 4 := by exact_mod_cast (show (n:ℚ) ≤ 4 by linarith)
  have f : 0 < A := by exact_mod_cast (show (0:ℚ) < A by linarith)
  have g : A < n := by exact_mod_cast (show (A:ℚ) < n by linarith)
  have h0 : 0 ≤ B := by exact_mod_cast (show (0:ℚ) ≤ B by linarith [normSq_nonneg (a := b)])
  have h1 : 2*B ≤ n := by exact_mod_cast (show 2*(B:ℚ) ≤ n by linarith)
  refine ⟨A,B,eA,eB,table_applies _ (order.mul_mem ic (conjugate_integral ia))
    (by omega) m (by omega) g h0 h1 ?_ ?_ ?_ ?_ ?_⟩
  · rw [map_mul,normSq_star,en,eA]
  · rw [← eB,← real_top iso,← re_star (c*star a),star_mul,star_star]
  all_goals rw [← en,show c * star a = star (a * star c) by rw [star_mul,star_star]]
  all_goals simp only [imI_star,imJ_star,imK_star,abs_neg]
  · simpa [i] using central_bound h (u := i) (integral_of_test (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  · simpa [j] using central_bound h (u := j) (integral_of_test (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  simpa [k] using central_bound h (u := k) (integral_of_test (by decide +kernel))
    (by decide +kernel) (by decide +kernel)


end
end ACSP.Hurwitz.Arithmetic
