import ACSP.HurwitzConeWitness
import ACSP.HurwitzConeRow0
import ACSP.HurwitzConeRow1
import ACSP.HurwitzConeRow2
import ACSP.HurwitzConeRow3
import ACSP.HurwitzConeRow4
import ACSP.HurwitzConeRow5
import ACSP.HurwitzConeRow6
import ACSP.HurwitzConeRow7

/-!
# Both common-neighbour assertions for the arithmetic cusp complex

All eight tests use the kernel of Lean for the finite computations.
No covering input is used in either assertion.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

open ACSP.Hurwitz.Complex
open ACSP.Hurwitz.Words.Thirteen
open ACSP.Hurwitz.Words (H A B)

theorem all_cones (i : Fin 8) : ConeTest i := by
  apply Tuple.cones_of_search
  fin_cases i
  · exact Tuple.verified0
  · exact Tuple.verified1
  · exact Tuple.verified2
  · exact Tuple.verified3
  · exact Tuple.verified4
  · exact Tuple.verified5
  · exact Tuple.verified6
  · exact Tuple.verified7

theorem finite_geometry : Neighbours E U := by
  apply neighbours_of_checks
  apply from_representatives spans_eight
  rintro _ ⟨t,rfl⟩
  exact checks_from_cones t (all_cones t)

theorem presentation_of_flat_labels (h : Trivializes E Long) :
    ∃ e : H ≃* Projective, e A = generators.a ∧ e B = generators.b :=
  presentation_of_cones all_cones h


end
end ACSP.Hurwitz.Arithmetic
