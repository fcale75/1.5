import ACSP.HurwitzEntryLevel

/-! # Entrywise criteria for both arithmetic subgroups

One may choose either primitive cube root in any characteristic two
field to evaluate the determinant.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)

open FiniteModel

theorem determinant_independent (g : Linear) {L : Type} [Field L] [CharP L 2]
    (w : L) (hw : w^2+w+1 = 0) :
    (matrixAtTwo z root g).det = 1 ↔ (matrixAtTwo w hw g).det = 1 := by
  change project g ∈ (deltaTwo z root).ker ↔ project g ∈ (deltaTwo w hw).ker
  rw [delta_kernel_independent z root w hw]

theorem gammaThree_criterion (g : Linear) :
    project g ∈ gammaThree ↔ (matrixAtTwo z root g).det = 1 ∧ CongruentSign 3 g := by
  rw [gammaThree,projective3,Splitting.actual_membership,
    determinant_independent _ _ g z root]

theorem gammaFive_criterion (g : Linear) :
    project g ∈ gammaFive ↔ (matrixAtTwo z root g).det = 1 ∧ CongruentSign 5 g := by
  rw [gammaFive,projective5,Splitting.actual_membership,
    determinant_independent _ _ g z root]

end
end ACSP.Hurwitz.Arithmetic
