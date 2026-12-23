import ACSP.HurwitzRotationImages
import Mathlib.Data.Fintype.EquivFin

/-!
# The 72-relator group embeds in the arithmetic lattice

If two diagonal matrices agree modulo sign, their first entries
determine both the common quaternion and the sign. The middle entry
then determines the second quaternion.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion
open ACSP.Hurwitz.Words.Thirteen

abbrev RotationIndex := Fin 12 × Bool × Fin 12

theorem rotation_image (x : RotationIndex) :
    Realizes (rep x.1) (signed x.2 * rep x.1) := by
  simpa only [one_mul] using (signed_both x.2).1.mul (rep_both x.1).2

def liftRotation (x : RotationIndex) := (rotation_image x).choose
def rotation (x : RotationIndex) := project (liftRotation x)

theorem rotation_matrix (x : RotationIndex) :
    mat (liftRotation x) = D (rep x.1) (signed x.2 * rep x.1) :=
  (rotation_image x).choose_spec.1

theorem rotation_realized (x : RotationIndex) :
    ∃ l ∈ Subgroup.closure rotationsSet, cusp l = rotation x :=
  (rotation_image x).choose_spec.2

theorem rotation_injective : Function.Injective rotation := by
  intro x y e
  unfold rotation at e
  rw [project_eq,rotation_matrix,rotation_matrix] at e
  rcases e with eq | eq
  · have a : rep y.1 = rep x.1 := congrArg (fun A : M => A 0 0) eq
    have b : signed y.2 * rep y.1 = signed x.2 * rep x.1 :=
      congrArg (fun A : M => A 1 1) eq
    rw [a] at b
    have m := congrArg (fun z => z * star (rep x.1)) b
    simp only [mul_assoc,rep_units,mul_one] at m
    exact Prod.ext (rep_distinct _ _ a.symm) (signed_distinct m.symm)
  · have a : rep y.1 = -rep x.1 := congrArg (fun A : M => A 0 0) eq
    exact (rep_sign _ _ a).elim

def enumeration : Fin 288 ≃ RotationIndex :=
  (Fintype.equivFinOfCardEq (by simp [RotationIndex] : Fintype.card RotationIndex = 288)).symm

theorem cusp_injective : Function.Injective cusp :=
  faithful_from_rotations (rotation ∘ enumeration) (rotation_injective.comp enumeration.injective)
    (fun j => rotation_realized (enumeration j))

theorem into_presentation :
    Function.Injective (gens.cuspHom gens_valid) := by
  intro a b e
  apply cusp_injective
  rw [← realize_cusp,← realize_cusp,e]

end
end ACSP.Hurwitz.Arithmetic
