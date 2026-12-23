import ACSP.NewvectorMatrix

/-! # Elementary matrices for the Kirillov model -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

def upper (t : P) : G where
  val := !![1,t;0,1]
  inv := !![1,-t;0,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def lower (t : P) : G where
  val := !![1,0;t,1]
  inv := !![1,0;-t,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def torus (a d : Pˣ) : G := Picard.diagGL ![a,d]

def swap (P : Type) [NormedField P] : GL (Fin 2) P where
  val := !![0,1;1,0]
  inv := !![0,1;1,0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem swap_lower (t : P) : swap P * lower t = upper t * swap P := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap,lower,upper,Matrix.mul_apply,Fin.sum_univ_two]

theorem torus_mul (a b c d : Pˣ) : torus a b * torus c d = torus (a*c) (b*d) := by
  unfold torus
  rw [← map_mul]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem torus_val (a d : Pˣ) : (torus a d).val = !![a.val,0;0,d.val] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus,Picard.diagGL_val]

set_option maxHeartbeats 800000 in
theorem eliminate (g : G) (d : Pˣ) (e : g.val 1 1 = d.val) :
    upper (-g.val 0 1 / d.val) * g * lower (-g.val 1 0 / d.val) =
      torus (GeneralLinearGroup.det g / d) d := by
  apply Units.ext
  rw [torus_val]
  ext i j
  have nd := d.ne_zero
  fin_cases i <;> fin_cases j <;>
    simp [upper,lower,Matrix.mul_apply,Fin.sum_univ_two,GeneralLinearGroup.val_det_apply,
      det_fin_two,Matrix.vecMul,dotProduct,e] <;> (try field_simp) <;> ring

end
end ACSP.ClassSet.Kirillov
