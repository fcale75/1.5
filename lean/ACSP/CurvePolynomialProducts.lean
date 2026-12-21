import ACSP.CurvePolynomialZeros

/-! # Multiplication of the polynomial sections

The multiplication rule uses y²=x³+y. The norm is multiplicative,
so multiplication adds pole orders and stays in the required spaces.
-/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] {n m : ℕ}

def make (A B : k[X]) (h : (normPoly A B).natDegree ≤ n) : Space k n :=
  (⟨A,((bound A B).mp h).1⟩,⟨B,((bound A B).mp h).2⟩)

def one (k : Type) [Field k] (n : ℕ) : Space k n :=
  make 1 0 (by simp [normPoly])

def read (z : Space k n) (x y : k) : k := z.1.val.eval x + y * z.2.val.eval x

theorem read_one (x y : k) : read (one k n) x y = 1 := by
  change (1 : k[X]).eval x + y * (0 : k[X]).eval x = 1
  simp

theorem one_ne (k : Type) [Field k] (n : ℕ) : one k n ≠ 0 :=
  fun h => one_ne_zero (congrArg (fun z : Space k n => z.1.val) h : (1 : k[X]) = 0)

theorem read_scale (z : Space k n) (c x y : k) :
    read (c • z) x y = c * read z x y := by
  change (c • z.1.val).eval x + y * (c • z.2.val).eval x = _
  simp only [smul_eq_C_mul,eval_mul,eval_C,read]
  ring

theorem read_sub (z w : Space k n) (x y : k) :
    read (z-w) x y = read z x y - read w x y := by
  change (z.1.val - w.1.val).eval x + y * (z.2.val - w.2.val).eval x = _
  rw [eval_sub,eval_sub,read,read]
  ring

variable [CharP k 2]

theorem mult_formula (A B U V : k[X]) :
    normPoly (A*U + X^3*B*V) (A*V + B*U + B*V) = normPoly A B * normPoly U V := by
  unfold normPoly
  grind

theorem mult_bound (z : Space k n) (w : Space k m) :
    (normPoly (z.1.val*w.1.val + X^3*z.2.val*w.2.val)
      (z.1.val*w.2.val + z.2.val*w.1.val + z.2.val*w.2.val)).natDegree ≤ n+m := by
  rw [mult_formula]
  exact natDegree_mul_le.trans (Nat.add_le_add (degree_le z) (degree_le w))

def times (z : Space k n) (w : Space k m) : Space k (n+m) :=
  make _ _ (mult_bound z w)

theorem poly_times (z : Space k n) (w : Space k m) :
    poly (times z w) = poly z * poly w :=
  mult_formula _ _ _ _

theorem read_times (z : Space k n) (w : Space k m) {x y : k}
    (h : (E k).toAffine.Nonsingular x y) :
    read (times z w) x y = read z x y * read w x y := by
  have e := (equation _ _).mp h.1
  simp only [read,times,make,eval_add,eval_mul,eval_pow,eval_X]
  grind

def power (z : Space k n) : (r : ℕ) → Space k (n*r)
  | 0 => one k _
  | r+1 => times (power z r) z

theorem poly_power (z : Space k n) (r : ℕ) :
    poly (power z r) = poly z ^ r := by
  induction r with
  | zero => simp [power,one,poly,make,normPoly]
  | succ r ih =>
    rw [power,poly_times,ih,pow_succ]

theorem read_power (z : Space k n) (r : ℕ) {x y : k}
    (h : (E k).toAffine.Nonsingular x y) :
    read (power z r) x y = read z x y ^ r := by
  induction r with
  | zero => rw [power,read_one,pow_zero]
  | succ r ih => rw [power,read_times _ _ h,ih,pow_succ]

theorem power_ne {z : Space k n} (nz : z ≠ 0) (r : ℕ) : power z r ≠ 0 := by
  intro e
  have h := poly_power z r
  rw [e] at h
  have zero : poly (0 : Space k (n*r)) = 0 := (norm_zero _ _).mpr ⟨rfl,rfl⟩
  exact pow_ne_zero r (nonzero nz) (h.symm.trans zero)

theorem vanishes_power (z : Space k n) {r : ℕ} (pos : 0 < r) (P : Points k) :
    vanishes (power z r) P ↔ vanishes z P := by
  cases P with
  | zero =>
    rw [vanishes,vanishes,poly_power,natDegree_pow,mul_comm r,Nat.mul_lt_mul_right pos]
  | some x y h =>
    change read (power z r) x y = 0 ↔ read z x y = 0
    rw [read_power _ _ h,pow_eq_zero_iff pos.ne']

end
end ACSP.Inversion.HamiltonCurve.Pole
