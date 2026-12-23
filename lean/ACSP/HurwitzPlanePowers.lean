import ACSP.HurwitzIntegralOuter

/-! # An opposite pair of elementary matrices suffices over a prime field -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F

def minusUpper (F : Type) [Field F] : SpecialLinearGroup (Fin 2) F :=
  Matrix.SpecialLinearGroup.transvection zero_ne_one (-1)

def plusLower (F : Type) [Field F] : SpecialLinearGroup (Fin 2) F :=
  Matrix.SpecialLinearGroup.transvection one_ne_zero 1

theorem exchange_word :
    minusUpper F * plusLower F * minusUpper F = w F := by
  apply Subtype.ext
  change (minusUpper F).val * (plusLower F).val * (minusUpper F).val = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minusUpper,plusLower,Matrix.SpecialLinearGroup.transvection,
      Matrix.transvection,Matrix.mul_apply,Fin.sum_univ_two,w]

theorem minus_power (r : ℕ) :
    minusUpper F ^ r = Matrix.SpecialLinearGroup.transvection zero_ne_one (-(r : F)) := by
  induction r with
  | zero => simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]
  | succ r ih =>
    rw [pow_succ,ih,Nat.cast_succ,neg_add,Matrix.SpecialLinearGroup.transvection_add]
    rfl

theorem first_power {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    minusUpper (ZMod p) ^ (- (2*t)).val = n t := by
  rw [minus_power,ZMod.natCast_zmod_val,neg_neg]
  rfl

end
end ACSP.Hurwitz.FiniteModel.Blocks
