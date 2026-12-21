import ACSP.HurwitzPacked

/-! # Linearity of the two integer multiplications

A mask selects bits of the input. Multiplication by a fixed number
is binary linear on these bits if their shifted copies do not overlap.
Certify disjointness by doubling the pattern one block at a time.
-/
namespace ACSP.Hurwitz.Machine

theorem xor_sum (a b : ℕ) (h : a &&& b = 0) : a ^^^ b = a + b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases zero : a = 0
    · simp [zero]
    have e : (a ^^^ b) / 2 = a / 2 + b / 2 := by
      rw [Nat.xor_div_two]
      apply ih _ (by omega)
      rw [← Nat.and_div_two,h]
    have low := Nat.and_mod_two_eq_one (a := a) (b := b)
    rw [h] at low
    have bit := Nat.xor_mod_two_eq_one (a := a) (b := b)
    omega

theorem left_xor (a b i : ℕ) : (a ^^^ b) <<< i = (a <<< i) ^^^ (b <<< i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftLeft,Nat.testBit_xor]
  cases decide (j ≥ i) <;> simp

theorem left_and (a b i : ℕ) : (a &&& b) <<< i = (a <<< i) &&& (b <<< i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftLeft,Nat.testBit_and]
  cases decide (j ≥ i) <;> simp

theorem pick (x m i : ℕ) : x &&& (m <<< i) = ((x >>> i) &&& m) <<< i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases le : i ≤ j
  · simp [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,le]
  simp [Nat.testBit_shiftLeft,le]

theorem shift_mul (x i a : ℕ) : (x <<< i)*a = (x*a) <<< i := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.mul_right_comm]

def select (m a x : ℕ) := (x &&& m)*a

structure Safe (m a : ℕ) : Prop where
  support : ∀ x, select m a x &&& (m*a) = select m a x
  linear : ∀ x y, select m a (x ^^^ y) = select m a x ^^^ select m a y

variable {m n a : ℕ}

theorem single (a : ℕ) : Safe 1 a := by
  constructor
  · intro x
    unfold select
    rw [Nat.and_one_is_mod,one_mul]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h]
  intro x y
  unfold select
  rw [Nat.and_xor_distrib_right,Nat.and_one_is_mod,Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one y with g|g <;> simp [h,g]

theorem Safe.shift (h : Safe m a) (i : ℕ) : Safe (m <<< i) a := by
  have e (x : ℕ) : select (m <<< i) a x = (select m a (x >>> i)) <<< i := by
    rw [select,pick,shift_mul]; rfl
  constructor
  · intro x
    rw [e,shift_mul,← left_and,h.support]
  intro x y
  rw [e,e,e,Nat.shiftRight_xor_distrib,h.linear,left_xor]

theorem disjoint_bits {x y : ℕ} (hx : x &&& m = x) (hy : y &&& n = y)
    (sep : m &&& n = 0) : x &&& y = 0 := by
  calc
    _ = (x &&& m) &&& (y &&& n) := by rw [hx,hy]
    _ = x &&& ((m &&& n) &&& y) := by rw [Nat.and_assoc x m,Nat.and_comm y n,Nat.and_assoc m n]
    _ = 0 := by simp [sep]

theorem Safe.join (h : Safe m a) (k : Safe n a)
    (src : m &&& n = 0) (dst : m*a &&& (n*a) = 0) : Safe (m ^^^ n) a := by
  have e (x : ℕ) : select (m ^^^ n) a x = select m a x ^^^ select n a x := by
    rw [xor_sum _ _ (disjoint_bits (h.support x) (k.support x) dst)]
    unfold select
    rw [Nat.and_xor_distrib_left,xor_sum _ _ (disjoint_bits
      (by rw [Nat.and_assoc,Nat.and_self]) (by rw [Nat.and_assoc,Nat.and_self]) src),add_mul]
  constructor
  · intro x
    have l := disjoint_bits (h.support x) (Nat.and_self _) dst
    have r := disjoint_bits (k.support x) (Nat.and_self _) ((Nat.and_comm _ _).trans dst)
    rw [e,xor_sum m n src,add_mul,← xor_sum _ _ dst,Nat.and_xor_distrib_right,
      Nat.and_xor_distrib_left,Nat.and_xor_distrib_left,h.support,k.support,l,r]
    simp
  intro x y
  rw [e,e,e,h.linear,k.linear]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  generalize (select m a x).testBit i = b
  generalize (select n a x).testBit i = c
  generalize (select m a y).testBit i = d
  generalize (select n a y).testBit i = f
  cases b <;> cases c <;> cases d <;> cases f <;> rfl

def pattern (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => let u := pattern s n; u ^^^ (u <<< (s*2^n))

def test (s a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let u := pattern s n
    let v := u <<< (s*2^n)
    test s a n && (u &&& v == 0) && (u*a &&& (v*a) == 0)

theorem safe_pattern (s a n : ℕ) (h : test s a n = true) : Safe (pattern s n) a := by
  induction n with
  | zero => exact single a
  | succ n ih =>
    simp only [test,Bool.and_eq_true,beq_iff_eq] at h
    have k := ih h.1.1
    exact k.join (k.shift _) h.1.2 h.2

def clean (l : ℕ) : Bool :=
  let w := (2^l : ℕ)
  pattern 1 l == 2^w - 1 && pattern (w+1) l == stripe (w+1) w &&
    test 1 (stripe (w+1) w) l && test (w+1) (stripe w w) l

theorem parity_xor (l x y : ℕ) : parity l (x ^^^ y) = parity l x ^^^ parity l y := by
  induction l generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,parity,Nat.shiftRight_xor_distrib,← ih]
    congr 1
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor,Nat.testBit_shiftRight]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

theorem act_xor (l : ℕ) (h : clean l = true) (m x y : ℕ) :
    act l m (x ^^^ y) = act l m x ^^^ act l m y := by
  simp only [clean,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨r,s⟩,f⟩,g⟩ := h
  have u := safe_pattern _ _ _ f
  have v := safe_pattern _ _ _ g
  rw [r] at u
  rw [s] at v
  have a := u.linear
  have b := v.linear
  unfold select at a b
  unfold act
  dsimp only
  rw [a,Nat.and_xor_distrib_right,parity_xor,b,Nat.shiftRight_xor_distrib,
    Nat.and_xor_distrib_right]

theorem by_columns (P : ℕ → Prop) (add : ∀ x y, P x → P y → P (x ^^^ y)) (zero : P 0)
    (w : ℕ) (col : ∀ i < w, P (2^i)) (x : ℕ) (h : x < 2^w) : P x := by
  induction w generalizing x with
  | zero => rw [show x = 0 by rw [pow_zero] at h; omega]; exact zero
  | succ w ih =>
    have step := ih (fun i hi => col i (by omega))
    by_cases lt : x < 2^w
    · exact step x lt
    rw [pow_succ] at h
    have small : x - 2^w < 2^w := by omega
    have dis : (x - 2^w) &&& 2^w = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases eq : w = i
      · subst i
        simp [Nat.testBit_lt_two_pow small]
      simp [eq]
    have t := add _ _ (step _ small) (col w (by omega))
    rwa [xor_sum _ _ dis,Nat.sub_add_cancel (by omega)] at t

theorem truncate (l m x : ℕ) :
    act l m (x &&& (2^(2^l : ℕ) - 1)) = act l m x := by
  unfold act
  dsimp only
  rw [Nat.and_assoc,Nat.and_self]

end ACSP.Hurwitz.Machine
