import ACSP.HurwitzResidualDeterminant

/-! # Both generators have determinant σ² in the residue field -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)

def entryDigits : Gen → Matrix (Fin 3) (Fin 3) Tuple
  | false => !![(0,0,0,0), (0,0,0,0), (0,0,-1,1);
                (0,0,0,0), (-1,-1,0,1), (0,0,0,0);
                (0,0,-1,1), (0,0,0,0), (0,0,0,0)]
  | true => !![(0,0,0,0), (0,0,0,0), (1,0,0,0);
               (0,0,0,0), (1,0,0,-1), (-1,0,0,0);
               (1,0,0,0), (1,0,0,-1), (-1,0,0,1)]

set_option maxHeartbeats 2000000 in
theorem generator_digits (w : Gen) (i j : Fin 3) :
    digits (mat (generatorLift w) i j) = entryDigits w i j := by
  cases w <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem generator_residue (w : Gen) :
    deltaTwo z root (project (generatorLift w)) = z^2 := by
  rw [delta_linear,Matrix.det_fin_three]
  simp only [at_two_entry,generator_digits]
  cases w <;> simp [entryDigits,residueValue,CharTwo.neg_eq,CharTwo.sub_eq_add,
    CharTwo.add_self_eq_zero]
  · linear_combination z * root
  linear_combination -root + (z+1) * (CharTwo.two_eq_zero (R := K))

include root in
theorem squared_root : (z^2)^2 + z^2 + 1 = 0 := by
  have h := congrArg (fun x : K => x^2) root
  simpa only [CharTwo.add_sq,one_pow,zero_pow (by decide : 2 ≠ 0)] using h

theorem determinant_cubic :
    (deltaTwo z root).comp wordMap = character (z^2) (squared_root z root) := by
  have eq : ((deltaTwo z root).comp wordMap).toHomUnits =
      (character (z^2) (squared_root z root)).toHomUnits := by
    apply PresentedGroup.ext
    intro w
    apply Units.ext
    rw [MonoidHom.coe_toHomUnits,MonoidHom.coe_toHomUnits,MonoidHom.comp_apply,
      word_generator,generator_residue]
    change z^2 = (z^2)^(cubic (PresentedGroup.of w)).toAdd.val
    rw [cubic_generator,show unit.toAdd.val = 1 from rfl,pow_one]
  apply MonoidHom.ext
  intro w
  exact congrArg (fun f : H →* Kˣ => (f w : K)) eq

end
end ACSP.Hurwitz.Arithmetic
