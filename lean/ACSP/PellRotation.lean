import ACSP.PellUnit
import ACSP.DiagonalForm

/-!
# Scalar rotations in two quaternionic coordinates

In coordinates j and l multiply x_j + x_l √r by u. The remaining
coordinates are unchanged.
-/
namespace ACSP.Arithmetic.Pell
open NumberField NumberField.Units
noncomputable section
open Hermitian Hermitian.QuaternionModel Module
variable {F D I : Type} [Field F] [DivisionRing D] [Algebra F D] [DecidableEq I]
    {r : F} (l j : I)
local notation "E" => QuadraticAlgebra F r 0
local notation "f" => algebraMap F D

def rotate (u : E) : (I → D) →ₗ[D] (I → D) where
  toFun x i := if i = l then x l * (f) u.re + x j * (f) u.im
    else if i = j then x j * (f) u.re + x l * (f) (r*u.im) else x i
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,add_mul]
    split
    · abel
    split <;> abel
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]
    split
    · rw [mul_add]
    split <;> first | rw [mul_add] | rfl

theorem left (u : E) (x : I → D) :
    rotate l j u x l = x l * (f) u.re + x j * (f) u.im := by simp [rotate]

variable {l j}
theorem right (ne : l ≠ j) (u : E) (x : I → D) :
    rotate l j u x j = x j * (f) u.re + x l * (f) (r*u.im) := by simp [rotate,Ne.symm ne]

theorem away {i : I} (a : i ≠ l) (b : i ≠ j) (u : E) (x : I → D) :
    rotate l j u x i = x i := by simp [rotate,a,b]

theorem rotate_mul (ne : l ≠ j) (u w : E) (x : I → D) :
    rotate l j u (rotate l j w x) = rotate l j (u*w) x := by
  funext i
  by_cases a : i = l
  · subst i
    rw [left,left,right ne,left,add_mul,add_mul]
    simp only [mul_assoc,← map_mul]
    rw [show (u*w).re = w.re*u.re + (r*w.im)*u.im by simp; ring,
        show (u*w).im = w.im*u.re + w.re*u.im by simp; ring]
    rw [map_add,map_add,mul_add,mul_add]
    simp only [mul_assoc]
    abel
  by_cases b : i = j
  · subst i
    rw [right ne,right ne,left,right ne,add_mul,add_mul]
    simp only [mul_assoc,← map_mul]
    rw [show (u*w).re = w.re*u.re + w.im*(r*u.im) by simp; ring,
        show r*(u*w).im = (r*w.im)*u.re + w.re*(r*u.im) by simp; ring]
    rw [map_add,map_add,mul_add,mul_add]
    simp only [mul_assoc]
    abel
  rw [away a b,away a b,away a b]

theorem rotate_one (x : I → D) : rotate l j (1:E) x = x := by
  have re : (1:E).re = 1 := rfl
  have im : (1:E).im = 0 := rfl
  funext i
  by_cases h : i = l
  · subst i; simp [rotate,re,im]
  by_cases a : i = j
  · subst i; simp [rotate,h,re,im]
  exact away h a _ _

end
end ACSP.Arithmetic.Pell
