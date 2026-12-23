import ACSP.HurwitzPlaneImage
import ACSP.HurwitzSplitOrderMatrix

/-! # Integral reduced trace and the finite symplectic action -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Matrix
noncomputable section

def reducedTrace (A : M) : ℤ := ∑ i, (digits (A i i)).tr

theorem trace_image {F : Type} [Field F] (S : Splitting F) (x : Tuple) :
    (S.image x).trace = (x.tr : F) := by
  simp only [trace,diag_apply,Fin.sum_univ_two,Splitting.image,Tuple.tr,
    Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  change ((x.1 : F) + _ + _ + _) + ((x.1 : F) + _ - _ - _) = _
  linear_combination (x.2.2.2 : F) * S.twice

theorem trace_six {F : Type} [Field F] (S : Splitting F) (g : Linear) :
    (S.six g).trace = (reducedTrace (mat g) : F) := by
  let a := fun t : Fin 3 × Fin 2 =>
    S.image (digits (mat g t.1 t.1)) t.2 t.2
  calc
    _ = ∑ t, a t := Fintype.sum_equiv pairedIndex _ a fun i => S.six_entry g i i
    _ = _ := by
      rw [Fintype.sum_prod_type,reducedTrace,Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => trace_image S (digits (mat g i i))

theorem re_three (f : Fin 3 → Q) : (∑ i, f i).re = ∑ i, (f i).re := by
  simp [Fin.sum_univ_succ]

theorem re_pair (a b : Q) : (a*b).re = (b*a).re := by
  rw [Quaternion.re_mul,Quaternion.re_mul]
  ring

theorem reducedTrace_eq (A : M) (h : Integral A) :
    (reducedTrace A : ℚ) = 2 * (A.trace).re := by
  rw [reducedTrace,Int.cast_sum,trace,re_three,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Tuple.value_tr,val_digits (h i i)]
  rfl

theorem re_trace_comm (A B : M) : (A * B).trace.re = (B * A).trace.re := by
  simp only [trace,diag_apply,Matrix.mul_apply,re_three]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => re_pair _ _

theorem trace_rows (g : Linear) :
    (reducedTrace (mat g) : ℚ) = 2 * (rowMatrix (toPlane g)).trace.re := by
  rw [reducedTrace_eq (mat g) g.property.1,toPlane_rows,asRows,trace_conjTranspose,
    Quaternion.re_star,re_trace_comm,← Matrix.mul_assoc,basisJ_inverse,one_mul]

end
end ACSP.Hurwitz.Arithmetic
