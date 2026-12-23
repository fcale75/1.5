import ACSP.HurwitzIntegralDigits

/-! # Splitting the Hurwitz order in odd characteristic

The images of i and j are (0,1;-1,0) and (r,s;s,-r).
The half in the parameter gives the coordinates of σ.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
variable {F : Type} [Field F]
local notation "M₂" => Matrix (Fin 2) (Fin 2) F

structure Splitting (F : Type) [Field F] where
  r : F
  s : F
  half : F
  norm : r^2+s^2 = -1
  twice : 2*half = 1

namespace Splitting
variable (S : Splitting F)

def image (x : Tuple) : M₂ :=
  let d := (x.2.2.2 : F) * S.half
  let a := (x.1 : F) + d
  let b := (x.2.1 : F) + d
  let c := (x.2.2.1 : F) + d
  !![a + S.r*c + S.s*d, b + S.s*c - S.r*d;
     -b + S.s*c - S.r*d, a - S.r*c - S.s*d]

theorem image_one : S.image (digits 1) = 1 := by
  rw [show digits 1 = (1,0,0,0) by decide +kernel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [image]

theorem image_zero : S.image (digits 0) = 0 := by
  rw [show digits 0 = (0,0,0,0) by decide +kernel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [image]

theorem image_add (x y : Tuple) : S.image (x.add y) = S.image x + S.image y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [image,Tuple.add] <;> ring

set_option maxHeartbeats 3000000 in
theorem image_prod (x y : Tuple) : S.image (x.prod y) = S.image x * S.image y := by
  have two : (2:F) ≠ 0 := left_ne_zero_of_mul_eq_one S.twice
  have half : S.half = 1/2 := (eq_div_iff two).mpr ((mul_comm _ _).trans S.twice)
  have norm : S.r^2 = -1 - S.s^2 := eq_sub_of_add_eq S.norm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [image,Tuple.prod,Matrix.mul_apply,Fin.sum_univ_succ,half] <;>
    field_simp <;> ring_nf <;> simp only [norm] <;> ring

def reduce : order →+* M₂ where
  toFun x := S.image (digits x.val)
  map_one' := S.image_one
  map_zero' := S.image_zero
  map_add' x y := by
    change S.image (digits (x.val+y.val)) = _
    rw [digits_add x.property y.property,image_add]
  map_mul' x y := by
    change S.image (digits (x.val*y.val)) = _
    rw [digits_mul x.property y.property,image_prod]

end Splitting

end
end ACSP.Hurwitz.Arithmetic
