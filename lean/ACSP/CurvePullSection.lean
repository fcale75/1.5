import ACSP.CurvePullPolynomial

/-! # Pullback preserves the inverse image of every zero set -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {p : ℕ}
namespace OddMap
variable (M : OddMap k p)

theorem pull_section (z : Space k n) (pos : 0 < n) :
    M.Pull n (read z) (vanishes z 0) := by
  let A := z.1.val
  let B := z.2.val
  have deg : (normPoly A B).natDegree ≤ n := degree_le z
  have ax : 0 + 2*A.natDegree ≤ n := by
    by_cases hb : B = 0
    · simp [normPoly,hb,natDegree_pow] at deg
      omega
    rw [norm_degree hb] at deg
    omega
  have bx : B = 0 ∨ 3 + 2*B.natDegree ≤ n := by
    by_cases hb : B = 0
    · exact Or.inl hb
    rw [norm_degree hb] at deg
    omega
  have one : M.Pull 0 (fun _ _ => 1) False := by simpa using M.pull_const 0 1
  have e := (one.polynomial A (Or.inr ax)).add (M.pull_y.polynomial B bx)
    (by rcases bx with b|b; exact Or.inr (Or.inl b); omega)
  have ev : (A = 0 ∨ 0 + 2*A.natDegree < n) ∧ (B = 0 ∨ 3+2*B.natDegree < n) ↔
      vanishes z 0 := by
    change _ ↔ (normPoly A B).natDegree < n
    have a : A = 0 ∨ 0 + 2*A.natDegree < n ↔ 2*A.natDegree < n := by
      by_cases ha : A = 0
      · rw [ha,natDegree_zero]; omega
      simp [ha]
    rw [a]
    by_cases hb : B = 0
    · simp [hb,normPoly,natDegree_pow]
    rw [norm_degree hb,or_iff_right hb,max_lt_iff]
  rw [ev] at e
  simp only [one_mul] at e
  exact e

theorem pull_exists {m : ℕ} (size : m = n * p^2) (pos : 0 < n) (z : Space k n) :
    ∃ w : Space k m,
      (∀ P : Points k, vanishes w P ↔ vanishes z (p • P)) ∧
      ∀ {x y a b} (h : (E k).toAffine.Nonsingular x y) (g : (E k).toAffine.Nonsingular a b),
        p • Point.some x y h = Point.some a b g →
        read w x y = M.s.eval x ^ n * read z a b := by
  subst m
  obtain ⟨v,bd,low,tor,ev⟩ := M.pull_section z pos
  obtain ⟨A,B,rfl⟩ := represent v
  rw [order_expr] at bd
  refine ⟨make A B bd,?_,?_⟩
  · intro P
    cases P with
    | zero =>
      rw [← Point.zero_def,smul_zero,← low]
      change (normPoly A B).natDegree < n*p^2 ↔ _
      rw [← order_expr]
      refine ⟨Or.inr,?_⟩
      rintro (h|h)
      · rw [h,order_zero]
        exact Nat.mul_pos pos (M.den ▸ Nat.succ_pos _)
      exact h
    | some x y h =>
      change read (make A B bd) x y = 0 ↔ _
      change A.eval x + y*B.eval x = 0 ↔ _
      rw [← value_expr h]
      cases e : p • Point.some x y h with
      | zero => exact tor h e
      | some a b g =>
        rw [ev h g e,mul_eq_zero,or_iff_right (pow_ne_zero n (M.finite_value h g e).1)]
        rfl
  · intro x y a b h g e
    exact (value_expr h A B).symm.trans (ev h g e)

end OddMap

end
end ACSP.Inversion.HamiltonCurve.Pole
