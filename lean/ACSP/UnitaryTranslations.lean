import ACSP.UnitaryGram
import ACSP.SpecialPerfect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# The two groups of translations in a ternary unitary group

In a basis consisting of a hyperbolic pair in positions 0, 2 and
an orthogonal vector of length c in position 1, the upper triangular
unipotent matrices depend on one quadratic-field parameter y and
one trace-zero parameter z. Reversing the axes gives the other group.
-/
namespace ACSP.QuasiSplit
open Matrix
open scoped Matrix
noncomputable section
local notation "Mat" => Matrix (Fin 3) (Fin 3)
local notation "SL" => SpecialLinearGroup (Fin 3)
variable {E : Type} [Field E]

def flag (b : Bool) (x y z : E) : SL E :=
  if b then
    ⟨!![1,x,z; 0,1,y; 0,0,1],by simp [Matrix.det_fin_three]⟩
  else
    ⟨!![1,0,0; y,1,0; z,x,1],by simp [Matrix.det_fin_three]⟩

theorem flag_zero (b : Bool) : flag b (0 : E) 0 0 = 1 := by
  apply Subtype.ext
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [flag]

theorem flag_mul (b : Bool) (x y z x' y' z' : E) :
    flag b x y z * flag b x' y' z' = flag b (x+x') (y+y') (z+z'+x*y') := by
  apply Subtype.ext
  ext i j
  rw [SpecialLinearGroup.coe_mul,Matrix.mul_apply]
  cases b <;> fin_cases i <;> fin_cases j <;> simp [flag,Fin.sum_univ_succ] <;> ring

def witt (c : E) : Mat E := !![0,0,1; 0,c,0; 1,0,0]

variable [StarRing E] [CharZero E]

def translate (b : Bool) (c y z : E) : SL E :=
  flag b (-c * star y) y (z - c * y * star y / 2)

omit [CharZero E] in
theorem translate_zero (b : Bool) (c : E) : translate b c 0 0 = 1 := by
  simp [translate,flag_zero]

theorem translate_inv (b : Bool) (c y z : E) :
    (translate b c y z)⁻¹ = translate b c (-y) (-z) := by
  rw [inv_eq_iff_mul_eq_one,translate,translate,flag_mul,star_neg]
  rw [show -c * star y + -c * -star y = 0 by ring,add_neg_cancel,
    show z - c * y * star y / 2 + (-z - c * -y * -star y / 2) + -c * star y * -y = 0 by ring,
    flag_zero]

set_option maxHeartbeats 700000 in
theorem unitary (b : Bool) {c : E} (hc : star c = c) (y : E) {z : E} (hz : star z = -z) :
    (translate b c y z).valᵀ * witt c *
      (starRingEnd E).mapMatrix (translate b c y z).val = witt c := by
  have se (u : E) : starRingEnd E u = star u := rfl
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [translate,flag,witt,Matrix.mul_apply,Fin.sum_univ_succ,se,hc,hz,star_div₀] <;> ring

end
end ACSP.QuasiSplit
