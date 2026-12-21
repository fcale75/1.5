import ACSP.CurveMultipleDegree

/-! # The rational function for the abscissa of nP -/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

namespace Abscissa


structure Multiple (k : Type) [Field k] [CharP k 2] (n : ℕ) where
  top : k[X]
  bottom : k[X]
  formula : Formula n top bottom
  degree : top.natDegree = n^2
  proper : bottom.natDegree < top.natDegree
  derivative_den : derivative bottom = 0
  separable : Odd n → derivative top = bottom

namespace Multiple

def one : Multiple k 1 where
  top := X
  bottom := 1
  formula x y h := by
    rw [one_smul,eval_X,eval_one]
    exact ⟨1,one_ne_zero,(one_mul _).symm,(one_mul _).symm⟩
  degree := by simp
  proper := by simp
  derivative_den := derivative_one
  separable _ := derivative_X

def twice : Multiple k 2 where
  top := X^4
  bottom := 1
  formula x y h := by
    obtain ⟨z,hz,e⟩ := twice_x x y h
    rw [e,eval_pow,eval_X,eval_one]
    exact ⟨1,one_ne_zero,(one_mul _).symm,(one_mul _).symm⟩
  degree := by simp
  proper := by simp
  derivative_den := derivative_one
  separable h := by obtain ⟨n,hn⟩ := h; omega

variable [IsAlgClosed k]

theorem next {m : ℕ} (C : Multiple k m) (A : Multiple k (m+1)) :
    Nonempty (Multiple k (m+2)) := by
  have pos : 0 < C.top.natDegree := Nat.zero_lt_of_lt C.proper
  obtain ⟨u,v,p⟩ := C.formula.next_pair A.formula pos
  have grows : C.top.natDegree ≤ A.top.natDegree := by
    rw [C.degree,A.degree]
    exact Nat.pow_le_pow_left (Nat.le_succ _) _
  obtain ⟨deg,small⟩ := p.degree grows C.proper A.proper
  obtain ⟨dv,du⟩ := p.derivative (C.formula.nonzero_den pos) C.derivative_den
  refine ⟨u,v,C.formula.next A.formula p,?_,small,dv,?_⟩
  · rw [C.degree,A.degree] at deg
    nlinarith
  · rintro ⟨t,ht⟩
    apply du
    exact C.separable ⟨t-1,by omega⟩

theorem consecutive (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ) :
    Nonempty (Multiple k (n+1)) ∧ Nonempty (Multiple k (n+2)) := by
  induction n with
  | zero => exact ⟨⟨one⟩,⟨twice⟩⟩
  | succ n ih => exact ⟨ih.2,next ih.1.some ih.2.some⟩

def of_pos (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (m : ℕ) (h : 0 < m) :
    Multiple k m :=
  (Nat.sub_add_cancel h : m-1+1 = m) ▸ (consecutive k (m-1)).1.some

end Multiple

end Abscissa
end
end ACSP.Inversion.HamiltonCurve
