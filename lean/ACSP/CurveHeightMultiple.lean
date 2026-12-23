import ACSP.CurveHeightAddition

/-! # Multiplication by m increases the abscissa degree by at most m² -/
namespace ACSP.Inversion.HamiltonCurve.Abscissa
open WeierstrassCurve Polynomial Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

variable {f : AddMonoid.End (Points k)} {a b c d : k[X]} {m n : ℕ}

def substitute (p a b : k[X]) (m : ℕ) : k[X] :=
  ∑ i ∈ Finset.range (m+1), C (p.coeff i) * (a^i * b^(m-i))

omit [CharP k 2] in
theorem substitute_degree (p : k[X]) (m : ℕ) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n) :
    (substitute p a b m).natDegree ≤ m*n := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow]
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb)).trans
  rw [← add_mul,Nat.add_sub_of_le h]

omit [CharP k 2] in
theorem substitute_eval {p : k[X]} (hp : p.natDegree ≤ m) (x t : k)
    (e : a.eval x = b.eval x * t) :
    (substitute p a b m).eval x = b.eval x ^ m * p.eval t := by
  rw [substitute,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hp) t,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_pow,e,mul_pow]
  have q := pow_add (b.eval x) i (m-i)
  rw [Nat.add_sub_of_le h] at q
  rw [q]
  ring

theorem OnAffine.multiple (h : OnAffine f a b) (nz : b ≠ 0) (A : Multiple k m) :
    OnAffine (m • f) (substitute A.top a b (m^2)) (substitute A.bottom a b (m^2)) := by
  filter_upwards [h,eventually_eval_ne_zero_cofinite nz] with x hx ne
  intro y hy
  let P := Affine.Point.some x y hy
  obtain ⟨r,nr,e,t⟩ := hx y hy
  change Represents (m • f P) _ _
  change a.eval x = r * num (f P) at e
  change b.eval x = r * den (f P) at t
  cases w : f P with
  | zero => exact (ne (t.trans (by rw [w]; exact mul_zero r))).elim
  | some z u hz =>
    rw [w] at e t
    have bz : b.eval x = r := t.trans (mul_one r)
    have az : a.eval x = b.eval x * z := by rw [bz]; exact e
    rw [substitute_eval A.degree.le x z az,
      substitute_eval (A.proper.le.trans A.degree.le) x z az]
    obtain ⟨s,ns,l,q⟩ := A.formula z u hz
    refine ⟨_,mul_ne_zero (pow_ne_zero (m^2) ne) ns,?_,?_⟩
    · rw [l,mul_assoc]
    · rw [q,mul_assoc]

variable [IsAlgClosed k]

theorem OnAffine.denominator (h : OnAffine f a b) (g : OnAffine f c d) (nd : d ≠ 0) :
    b ≠ 0 := by
  obtain ⟨x,hx,gx,n⟩ := (h.and (g.and (eventually_eval_ne_zero_cofinite nd))).exists
  obtain ⟨y,hy⟩ := all_x x
  obtain ⟨r,nr,_,eq⟩ := hx y hy
  obtain ⟨s,_,_,e⟩ := gx y hy
  have ne := right_ne_zero_of_mul (e ▸ n : s * den (f (Affine.Point.some x y hy)) ≠ 0)
  intro z
  exact mul_ne_zero nr ne (eq.symm.trans (by simp [z]))

theorem BoundedX.multiple (h : BoundedX f n) (m : ℕ) (r : RationalX (m • f)) :
    BoundedX (m • f) (m^2*n) := by
  by_cases zero : m • f = 0
  · exact .inl zero
  obtain ⟨c,d,g,_,_,nd⟩ := r zero
  have pos : 0 < m := Nat.pos_of_ne_zero (fun e => zero (by subst m; exact zero_smul ℕ f))
  obtain ⟨a,b,eq,nz,l,t⟩ := h.resolve_left (fun e => zero (by rw [e,smul_zero]))
  have u := eq.multiple nz (Multiple.of_pos k m pos)
  exact .inr ⟨_,_,u,u.denominator g nd,substitute_degree _ _ l t,substitute_degree _ _ l t⟩

end
end ACSP.Inversion.HamiltonCurve.Abscissa
