import ACSP.HurwitzSixBottoms

/-!
# Excluding nonprimitive triples

A common right divisor of the entries of the first column divides
its pairing with the last column. That pairing is one. For a bottom
entry of norm four it suffices in the computation to try 1+i.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

def divisor (l : Fin 6) := if l = 5 then (1,1,0,0) else bottom l

def rightDivides (d v : Tuple) : Bool :=
  decide (prod (divide (prod v (conj d)) (norm d)) d = v)

theorem divisor_data : ∀ l, 1 < norm (divisor l) ∧
    rightDivides (divisor l) (bottom l) = true := by decide +kernel

theorem factor_of_test {d v : Tuple} (h : rightDivides d v = true) :
    ∃ x ∈ order, x * val d = val v := by
  rw [rightDivides,decide_eq_true_eq] at h
  exact ⟨_,integral _,(value_prod _ _).symm.trans (congrArg val h)⟩

theorem primitive (g : Linear) (x y : Tuple) (l : Fin 6)
    (a : mat g 0 0 = val x) (b : mat g 1 0 = val y) (c : mat g 2 0 = val (bottom l)) :
    (rightDivides (divisor l) y && rightDivides (divisor l) x) = false := by
  by_contra! h
  have z := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false h)
  obtain ⟨u,hu,eu⟩ := factor_of_test z.2
  obtain ⟨v,hv,ev⟩ := factor_of_test z.1
  obtain ⟨w,hw,ew⟩ := factor_of_test (divisor_data l).2
  have e := pairing g 2 0
  rw [a,b,c,← eu,← ev,← ew,← mul_assoc,← mul_assoc,← mul_assoc,← add_mul,← add_mul,
    show J 2 0 = 1 by rfl] at e
  have m := order.add_mem (order.add_mem
    (order.mul_mem (conjugate_integral (entry g 2 2)) hu)
    (order.mul_mem (conjugate_integral (entry g 1 2)) hv))
    (order.mul_mem (conjugate_integral (entry g 0 2)) hw)
  have unit := norm_unit m (integral (divisor l)) e
  have f := congrArg normSq e
  rw [map_mul,unit,one_mul,map_one,← value_norm] at f
  have k : norm (divisor l) = 1 := by exact_mod_cast f
  exact (ne_of_gt (divisor_data l).1) k

end Tuple


end
end ACSP.Hurwitz.Arithmetic
