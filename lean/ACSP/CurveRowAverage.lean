import ACSP.CurvePrimeTate

/-! # Averaging a matrix against the two quaternion generators -/
namespace ACSP.Arithmetic.HamiltonSplit
open Matrix SplitUnitary
noncomputable section
open scoped Matrix Classical
namespace RowPair
variable {R : Type} [CommRing R] {A B M N : Two R}


structure Relations (A B : Two R) : Prop where
  first : A * A = -1
  second : B * B = -1
  anti : B * A = -(A * B)

theorem Relations.swap (h : Relations A B) : Relations B A :=
  ⟨h.second,h.first,by rw [h.anti,neg_neg]⟩

theorem Relations.product (h : Relations A B) : Relations (B*A) A := by
  refine ⟨?_,h.first,?_⟩
  · rw [mul_assoc,← mul_assoc A B,h.swap.anti,neg_mul,mul_assoc B A A,h.first,
      mul_neg B 1,mul_one,neg_neg,h.second]
  · rw [← mul_assoc,h.swap.anti,neg_mul,mul_assoc]

def average (A B M N X : Two R) := X - A * X * M - B * (X - A * X * M) * N

theorem once (X : Two R) (a : A*A = -1) (m : M*M = -1) :
    A * (X - A * X * M) = (X - A * X * M) * M := by
  rw [mul_sub,← mul_assoc A,← mul_assoc A,a,neg_mul,one_mul,neg_mul,sub_neg_eq_add,
    sub_mul,mul_assoc _ M M,m,mul_neg,mul_one,sub_neg_eq_add,add_comm]

theorem intertwine (h : Relations A B) (g : Relations M N) (X : Two R) :
    A * average A B M N X = average A B M N X * M ∧
      B * average A B M N X = average A B M N X * N := by
  refine ⟨?_,once _ h.second g.second⟩
  let Y := X - A * X * M
  have e : A * Y = Y * M := once X h.first g.first
  change A * (Y - B * Y * N) = (Y - B * Y * N) * M
  rw [mul_sub,sub_mul,e,← mul_assoc A,← mul_assoc A,h.swap.anti,neg_mul,neg_mul,
    mul_assoc B A,e,← mul_assoc B Y,mul_assoc _ M N,g.swap.anti,mul_neg,neg_neg,
    mul_assoc _ N M]

theorem Relations.tr [IsDomain R] [NeZero (2:R)] (h : Relations A B) : trace A = 0 := by
  have e := trace_mul_comm (B*A) B
  rw [mul_assoc,h.swap.anti,mul_neg,← mul_assoc B B,h.second,neg_mul,one_mul,neg_neg,
    trace_neg] at e
  exact (mul_eq_zero.mp (show 2 * trace A = 0 by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e)).resolve_left
    (NeZero.ne _)

def column (i : Fin 2) : Two R := Matrix.single i 0 1

theorem nonzero [IsDomain R] [NeZero (2:R)] (h : Relations A B) (M N : Two R) :
    ∃ i : Fin 2, average A B M N (column i) ≠ 0 := by
  have e : ∑ i : Fin 2, average A B M N (column i) i 0 =
      2 - trace A * M 0 0 - trace B * N 0 0 + trace (B*A) * (M*N) 0 0 := by
    have expand (X : Two R) :
        average A B M N X = X - A*X*M - B*X*N + (B*A)*X*(M*N) := by
      rw [average,mul_sub B,sub_mul,sub_sub_eq_add_sub,add_sub_right_comm]
      simp only [mul_assoc]
    simp [expand,Fin.sum_univ_two,column,Matrix.mul_apply,Matrix.trace,Matrix.single_apply]
    ring
  rw [h.tr,h.swap.tr,h.product.tr,zero_mul,zero_mul,zero_mul,sub_zero,sub_zero,add_zero] at e
  by_contra! all
  simp only [all,Matrix.zero_apply,Finset.sum_const_zero] at e
  exact (NeZero.ne (2:R)) e.symm


end RowPair

end
end ACSP.Arithmetic.HamiltonSplit

