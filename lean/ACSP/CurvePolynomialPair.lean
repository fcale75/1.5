import ACSP.CurveAbscissaStep

/-! # Division by the coprime pair for the preceding multiple -/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

namespace Abscissa


variable [IsAlgClosed k]

def Formula (n : ℕ) (a b : k[X]) : Prop :=
  ∀ (x y : k) (h : (E k).toAffine.Nonsingular x y),
    Represents (n • Affine.Point.some x y h) (a.eval x) (b.eval x)

variable {a b c d u v : k[X]} {m : ℕ}

theorem Formula.coprime (form : Formula m c d) : IsCoprime c d := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k c d).mpr
  intro x
  obtain ⟨y,h⟩ := all_x x
  simpa using (form x y h).nonzero

theorem Formula.nonzero_den (form : Formula m c d) (pos : 0 < c.natDegree) : d ≠ 0 := by
  intro eq
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root c (ne_of_gt (natDegree_pos_iff_degree_pos.mp pos))
  obtain ⟨y,h⟩ := all_x x
  rcases (form x y h).nonzero with a|b
  · exact a hx
  · exact b (by simp [eq])

theorem Formula.relation (f : Formula m c d) (g : Formula (m+1) a b) :
    ((X*a)^2 + (a+X*b)*b)*d^2 + (a+X*b)^2*c^2 = b^2*(c*d) := by
  apply Polynomial.funext
  intro x
  obtain ⟨y,h⟩ := all_x x
  let P := Affine.Point.some x y h
  have prior : Represents ((m+1) • P - P) (c.eval x) (d.eval x) := by
    rw [succ_nsmul,add_sub_cancel_right]
    exact f x y h
  obtain ⟨r,s,⟨l,q,t⟩,_⟩ := Represents.step h ((m+1) • P) (g x y h) prior
  simp only [eval_add,eval_mul,eval_pow,eval_X]
  rw [← l,← q,← t]
  ring

theorem Formula.next_pair (f : Formula m c d) (g : Formula (m+1) a b)
    (pos : 0 < c.natDegree) : ∃ u v : k[X], Pair X a b c d u v := by
  let A := (X*a)^2 + (a+X*b)*b
  let B := (a+X*b)^2
  have eq : A*d^2+B*c^2 = b^2*(c*d) := f.relation g
  have cd := f.coprime
  have cA : c ∣ A := by
    apply cd.pow_right (n := 2) |>.dvd_of_dvd_mul_right
    refine ⟨b^2*d-B*c,?_⟩
    linear_combination eq
  have dB : d ∣ B := by
    apply cd.symm.pow_right (n := 2) |>.dvd_of_dvd_mul_right
    refine ⟨b^2*c-A*d,?_⟩
    linear_combination eq
  obtain ⟨u,l⟩ := cA
  obtain ⟨v,r⟩ := dB
  have nc : c ≠ 0 := fun h => by simp [h] at pos
  refine ⟨u,v,l.symm,?_,r.symm⟩
  apply mul_right_cancel₀ (mul_ne_zero nc (f.nonzero_den pos))
  rw [l,r] at eq
  linear_combination eq

omit [IsAlgClosed k] in
theorem Formula.next (f : Formula m c d) (g : Formula (m+1) a b)
    (pair : Pair X a b c d u v) : Formula (m+2) u v := by
  intro x y h
  let P := Affine.Point.some x y h
  have prior : Represents ((m+1) • P - P) (c.eval x) (d.eval x) := by
    rw [succ_nsmul,add_sub_cancel_right]
    exact f x y h
  obtain ⟨r,s,step,h'⟩ := Represents.step h ((m+1) • P) (g x y h) prior
  have ev : Pair x (a.eval x) (b.eval x) (c.eval x) (d.eval x) (u.eval x) (v.eval x) := by
    obtain ⟨A,B,C⟩ := pair
    simpa only [Pair,eval_add,eval_mul,eval_pow,eval_X] using And.intro (congrArg (eval x) A)
      (And.intro (congrArg (eval x) B) (congrArg (eval x) C))
  obtain ⟨l,r'⟩ := ev.unique step prior.nonzero
  rw [show m+2 = (m+1)+1 by rfl,succ_nsmul,l,r']
  exact h'

end Abscissa
end
end ACSP.Inversion.HamiltonCurve
