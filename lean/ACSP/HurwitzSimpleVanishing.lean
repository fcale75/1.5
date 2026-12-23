import ACSP.HurwitzRowsFive
import ACSP.HurwitzFixedMatrices

/-!
# Vanishing for the simple modules at 3 and 5

The only hypothesis on the representation in its binary basis is the
point-mass formula for the two generators. The relations, ranks and
fixed-vector computations use the same two matrices.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

open Module groupCohomology
noncomputable section

variable {V : Rep.{0} F H}

theorem simple_three (b : Basis (Fin 26) F V) (h : SimpleFormula b 3) :
    (matrix V b).rank = 26 ∧ finrank F (H1 V) = 0 := by
  have a := simple_action b 3 (.inl rfl) rfl h
  exact simpleThree V b (matching b _ a rowsThree rows_three) (no_fixed b fixed26 a)

theorem simple_five (b : Basis (Fin 248) F V) (h : SimpleFormula b 5) :
    (matrix V b).rank = 248 ∧ finrank F (H1 V) = 0 := by
  have a := simple_action b 5 (.inr rfl) rfl h
  exact simpleFive V b (matching b _ a rowsFive rows_five) (no_fixed b fixed248 a)

end
end ACSP.Hurwitz.Machine
