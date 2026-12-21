import ACSP.CurveMultiplication

/-! # The equation for the fiber of multiplication above a finite point -/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

namespace Abscissa


namespace Multiple
variable {m : ℕ} (A : Multiple k m) (a : k)

def fiber : k[X] := A.top - C a * A.bottom

theorem proper_fiber : (C a * A.bottom).natDegree < A.top.natDegree := by
  refine lt_of_le_of_lt natDegree_mul_le ?_
  simpa using A.proper

theorem fiber_degree : (A.fiber a).natDegree = m^2 := by
  rw [fiber,natDegree_sub_eq_left_of_natDegree_lt (A.proper_fiber a),A.degree]

theorem fiber_ne : A.fiber a ≠ 0 := by
  intro e
  rw [fiber,sub_eq_zero] at e
  exact (A.proper_fiber a).ne (congrArg natDegree e.symm)

theorem fiber_roots [IsAlgClosed k] (odd : Odd m) :
    Nat.card ((A.fiber a).rootSet k) = m^2 := by
  have sep : (A.fiber a).Separable := by
    change IsCoprime (A.fiber a) (derivative (A.fiber a))
    have diff : derivative (A.fiber a) = A.bottom := by
      simp [fiber,derivative_mul,A.separable odd,A.derivative_den]
    rw [diff]
    obtain ⟨u,v,e⟩ := A.formula.coprime
    refine ⟨u,v+u*C a,?_⟩
    unfold fiber
    linear_combination e
  rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree sep (IsAlgClosed.splits _),A.fiber_degree]

theorem root_iff {x y : k} (h : (E k).toAffine.Nonsingular x y) :
    x ∈ (A.fiber a).rootSet k ↔
      num (m • Affine.Point.some x y h) = a * den (m • Affine.Point.some x y h) := by
  obtain ⟨u,ne,p,q⟩ := A.formula x y h
  rw [mem_rootSet_of_ne (A.fiber_ne a)]
  have eq : aeval x (A.fiber a) = (A.fiber a).eval x := by simp
  rw [eq,fiber,eval_sub,eval_mul,eval_C,p,q,sub_eq_zero,mul_left_comm a]
  exact mul_right_inj' ne

end Multiple

theorem from_num {a b : k} (h : (E k).toAffine.Nonsingular a b)
    {P : Points k} (eq : num P = a * den P) :
    P = Affine.Point.some a b h ∨ P = -Affine.Point.some a b h := by
  cases P with
  | zero =>
    change (1 : k) = a * 0 at eq
    simp at eq
  | some x y hx =>
    change x = a * 1 at eq
    rw [mul_one] at eq
    subst x
    exact one_fiber h hx

end Abscissa
end
end ACSP.Inversion.HamiltonCurve
