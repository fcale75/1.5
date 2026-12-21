import ACSP.CurveOddMapOrder

/-! # Detecting vanishing above infinity under multiplication -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {m : ℕ} {v w : R k}

theorem lower.sub (hv : lower n v) (hw : lower n w) : lower n (v-w) := by
  by_cases pos : n = 0
  · simp only [pos,lower,Nat.not_lt_zero,or_false] at *
    rw [hv,hw,sub_zero]
  have small {z : R k} (h : lower n z) : order z < n := by
    rcases h with rfl|h
    · rw [order_zero]; omega
    exact h
  exact Or.inr ((order_sub (Nat.le_sub_one_of_lt (small hv)) (Nat.le_sub_one_of_lt (small hw))).trans_lt
    (by omega))

theorem lower.sum_iff (h : lower n v ∨ lower n w) :
    lower n (v+w) ↔ lower n v ∧ lower n w := by
  refine ⟨fun e => ?_,fun ⟨a,b⟩ => a.add b⟩
  rcases h with a|b
  · exact ⟨a,by simpa only [add_sub_cancel_left] using e.sub a⟩
  exact ⟨by simpa only [add_sub_cancel_right] using e.sub b,b⟩

theorem lower.product_iff (hv : order v ≤ n) (hw : order w ≤ m) :
    lower (n+m) (v*w) ↔ lower n v ∨ lower m w := by
  by_cases a : v = 0
  · simp [a,lower]
  by_cases b : w = 0
  · simp [b,lower]
  simp only [lower,a,b,mul_eq_zero,false_or,order_mul a b]
  omega

variable {p : ℕ}
namespace OddMap
variable (M : OddMap k p)

/-- The proposition C records vanishing at infinity on the target.
On the source this is read both at infinity and at affine torsion points. -/
def Pull (n : ℕ) (f : k → k → k) (C : Prop) : Prop :=
  ∃ v : R k, order v ≤ n*p^2 ∧ (lower (n*p^2) v ↔ C) ∧
    (∀ {x y} (h : (E k).toAffine.Nonsingular x y),
      p • Point.some x y h = 0 → (value h v = 0 ↔ C)) ∧
    ∀ {x y z t} (h : (E k).toAffine.Nonsingular x y)
      (g : (E k).toAffine.Nonsingular z t), p • Point.some x y h = Point.some z t g →
      value h v = M.s.eval x ^ n * f z t

variable {M} {f g : k → k → k} {A B : Prop}

theorem Pull.add (u : M.Pull n f A) (w : M.Pull n g B) (small : A ∨ B) :
    M.Pull n (fun x y => f x y + g x y) (A ∧ B) := by
  obtain ⟨v,hv,lv,tv,ev⟩ := u
  obtain ⟨r,hr,lr,tr,er⟩ := w
  refine ⟨v+r,order_add hv hr,?_,?_,?_⟩
  · rw [lower.sum_iff (by rwa [lv,lr]),lv,lr]
  · intro x y h e
    rw [map_add,← tv h e,← tr h e]
    rcases small with a|b
    · simp [(tv h e).mpr a]
    simp [(tr h e).mpr b]
  · intro x y z t h i e
    rw [map_add,ev h i e,er h i e,mul_add]

theorem Pull.mul (u : M.Pull n f A) (w : M.Pull m g B) :
    M.Pull (n+m) (fun x y => f x y * g x y) (A ∨ B) := by
  obtain ⟨v,hv,lv,tv,ev⟩ := u
  obtain ⟨r,hr,lr,tr,er⟩ := w
  refine ⟨v*r,?_,?_,?_,?_⟩
  · rw [add_mul]
    exact (order_prod _ _).trans (Nat.add_le_add hv hr)
  · rw [add_mul,lower.product_iff hv hr,lv,lr]
  · intro x y h e
    rw [map_mul,mul_eq_zero,tv h e,tr h e]
  · intro x y z t h i e
    rw [map_mul,ev h i e,er h i e,pow_add,mul_mul_mul_comm]

end OddMap

end
end ACSP.Inversion.HamiltonCurve.Pole
