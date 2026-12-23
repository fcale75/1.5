import ACSP.HurwitzSplitDimensions
import ACSP.HurwitzIntegerArithmetic

/-! # Exact integral coordinates of an element of the Hurwitz order -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section

def digits (q : Q) : Tuple :=
  ((q.re-q.imK).num,(q.imI-q.imK).num,(q.imJ-q.imK).num,(2*q.imK).num)

theorem digits_val (x : Tuple) : digits x.val = x := by
  rcases x with ⟨a,b,c,d⟩
  simp [digits,Tuple.val,coord,show (2:ℚ) * (d/2) = d by ring]

theorem val_digits {q : Q} (hq : q ∈ order) : (digits q).val = q := by
  obtain ⟨x,rfl⟩ := Tuple.of_order hq
  rw [digits_val]

theorem digits_add {x y : Q} (hx : x ∈ order) (hy : y ∈ order) :
    digits (x+y) = (digits x).add (digits y) := by
  apply Tuple.injective
  rw [val_digits (order.add_mem hx hy),Tuple.value_add,val_digits hx,val_digits hy]

theorem digits_mul {x y : Q} (hx : x ∈ order) (hy : y ∈ order) :
    digits (x*y) = (digits x).prod (digits y) := by
  apply Tuple.injective
  rw [val_digits (order.mul_mem hx hy),Tuple.value_prod,val_digits hx,val_digits hy]

end
end ACSP.Hurwitz.Arithmetic
