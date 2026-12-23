import ACSP.HurwitzResidueOrder

/-! # The determinant on the projective group at two -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)

def matrixAtTwo : Linear →* Matrix (Fin 3) (Fin 3) K :=
  (residueOrder z root).mapMatrix.toMonoidHom.comp integralRep

theorem at_two_entry (g : Linear) (i j : Fin 3) :
    matrixAtTwo z root g i j = residueValue z (digits (mat g i j)) := rfl

def determinantAtTwo : Linear →* K := Matrix.detMonoidHom.comp (matrixAtTwo z root)

theorem sign_at_two (g : Linear) (h : g ∈ signs) : determinantAtTwo z root g = 1 := by
  have eq : matrixAtTwo z root g = 1 := by
    change (residueOrder z root).mapMatrix (integralPart g) = 1
    rcases h with h|h
    · have e : integralPart g = 1 := by
        apply integral_unique
        rw [forget_integralPart,h,map_one]
      rw [e,map_one]
    have e : integralPart g = -1 := by
      apply integral_unique
      rw [forget_integralPart,h,map_neg,map_one]
    rw [e,map_neg,map_one]
    apply Matrix.ext
    intro i j
    rw [Matrix.neg_apply,CharTwo.neg_eq]
  rw [determinantAtTwo,MonoidHom.comp_apply,eq,map_one]

def deltaTwo : Projective →* K :=
  QuotientGroup.lift signs (determinantAtTwo z root)
    (fun g h => MonoidHom.mem_ker.mpr (sign_at_two z root g h))

theorem delta_linear (g : Linear) :
    deltaTwo z root (project g) = (matrixAtTwo z root g).det := rfl

end
end ACSP.Hurwitz.Arithmetic
