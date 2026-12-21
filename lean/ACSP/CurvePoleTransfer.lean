import ACSP.CurvePoleLeading

/-! # Homogeneous numerators for translation by a point -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {a b : k} {h : (E k).toAffine.Nonsingular a b}
    {f g : k → k → k} {c d : k} {m : ℕ}

/-- The two inputs to N are the denominator and numerator of the slope.
The two boundary values are the value of f at the translating point
and the leading coefficient of f at infinity. -/
def Transfer (h : (E k).toAffine.Nonsingular a b) (n : ℕ) (f : k → k → k) (c : k) : Prop :=
  ∃ N : R k → R k → R k,
    N (dx a) (dy b) ∈ idealAt a b ^ n ∧
    leading a n (N (dx a) (dy b)) (f a b) ∧
    value ((Affine.nonsingular_neg ..).mpr h) (N (dx a) (dy b)) = c ∧
    (∀ r t, t * dx a = dy b * r → r^n * N (dx a) (dy b) = dx a ^ n * N r t) ∧
    ∀ {x y} (p : (E k).toAffine.Nonsingular x y) r t l, value p t = l * value p r →
      value p (N r t) = value p r ^ n * f (l^2+x+a) (l * (l^2+x+a+a)+b+1)

theorem Transfer.add (u : Transfer h n f c) (v : Transfer h n g d) :
    Transfer h n (fun x y => f x y + g x y) (c+d) := by
  obtain ⟨N,i,j,s,q,w⟩ := u
  obtain ⟨M,i',j',s',q',w'⟩ := v
  refine ⟨fun r t => N r t + M r t,Ideal.add_mem _ i i',j.add j',?_,?_,?_⟩
  · rw [map_add,s,s']
  · intro r t e
    rw [mul_add,mul_add,q _ _ e,q' _ _ e]
  · intro x y p r t l e
    rw [map_add,w p _ _ _ e,w' p _ _ _ e,← mul_add]

theorem Transfer.mul (u : Transfer h n f c) (v : Transfer h m g d) :
    Transfer h (n+m) (fun x y => f x y * g x y) (c*d) := by
  obtain ⟨N,i,j,s,q,w⟩ := u
  obtain ⟨M,i',j',s',q',w'⟩ := v
  refine ⟨fun r t => N r t * M r t,?_,j.mul j',?_,?_,?_⟩
  · rw [pow_add]
    exact Ideal.mul_mem_mul i i'
  · rw [map_mul,s,s']
  · intro r t e
    rw [pow_add,pow_add,mul_mul_mul_comm,q _ _ e,q' _ _ e,mul_mul_mul_comm]
  · intro x y p r t l e
    rw [map_mul,w p _ _ _ e,w' p _ _ _ e,pow_add,mul_mul_mul_comm]

omit [CharP k 2] in
theorem Transfer.const (h : (E k).toAffine.Nonsingular a b) (n : ℕ) (c : k) :
    Transfer h n (fun _ _ => c) (if n = 0 then c else 0) := by
  refine ⟨fun r _ => scalar k c * r^n,?_,Or.inl (sub_self _),?_,?_,?_⟩
  · have mem : dx a ∈ idealAt a b := by
      rw [ideal_eq]
      exact Ideal.subset_span (by simp)
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow mem n)
  · rw [map_mul,value_scalar,map_pow,dx,map_sub,value_x,value_scalar,sub_self]
    split
    · next hn => rw [hn,pow_zero,mul_one]
    · next hn => rw [zero_pow hn,mul_zero]
  · intro r t _
    ring
  · intro x y p r t l _
    rw [map_mul,value_scalar,map_pow,mul_comm]

theorem Transfer.pow (u : Transfer h n f c) (r : ℕ) :
    Transfer h (n*r) (fun x y => f x y ^ r) (c^r) := by
  induction r with
  | zero => simpa using Transfer.const h 0 1
  | succ r ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul u

end
end ACSP.Inversion.HamiltonCurve.Pole
