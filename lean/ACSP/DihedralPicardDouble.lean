import ACSP.DihedralProductRows
import ACSP.PicardCubeDifference

/-! # Divisibility by two in the symmetric part of the Picard group

For symmetric L the cube gives
  (1+2X)*L + L = 2 ((1+X)*L + X*L).
This avoids evaluating the sign on each point of order two.
-/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix Inversion
noncomputable section
variable {D O C I : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D}

structure PicardAction (ι : OrderEmbedding O D) (I C : Type)
    [Fintype I] [DecidableEq I] [AddCommGroup C] where
  polar : C →+ Matrix I I D
  inv : C →+ C
  negate : ∀ x, polar x = 0 → inv x = -x
  pull : Matrix I I O → C →+ C
  identity : ∀ x, pull 1 x = x
  minus : ∀ g x, pull (-g) x = pull g (inv x)
  comm : ∀ g x, inv (pull g x) = pull g (inv x)
  adjoint : ∀ g x, polar (pull g x) = (ι.inc.mapMatrix g)ᴴ * polar x * ι.inc.mapMatrix g
  cube : ∀ x, CubeLaw (fun g : Multiplicative (Matrix I I O) => pull g.toAdd x)

namespace PicardAction
variable (B : PicardAction ι I C) {L : C}

theorem double_pull (symm : B.inv L = L) (X : Matrix I I O) :
    B.pull (1+X+X) L + L = (B.pull (1+X) L + B.pull X L) +
      (B.pull (1+X) L + B.pull X L) := by
  have h := (B.cube L).cube (.ofAdd (1+X)) (.ofAdd X) (.ofAdd (-X))
  change B.pull (1+X+X+ -X) L =
    B.pull (1+X+X) L + B.pull (1+X+ -X) L + B.pull (X+ -X) L -
      B.pull (1+X) L - B.pull X L - B.pull (-X) L at h
  have z : B.pull 0 L = 0 := (B.cube L).one
  rw [add_neg_cancel_right,add_neg_cancel_right,add_neg_cancel,z,B.identity,
    B.minus,symm] at h
  calc
    _ = (B.pull (1+X+X) L + L + 0 - B.pull (1+X) L - B.pull X L - B.pull X L)
          + B.pull (1+X) L + B.pull X L + B.pull X L := by abel
    _ = _ := by rw [← h]; abel

end PicardAction
end
end ACSP.Hermitian.Form.UnitPair.Frame
