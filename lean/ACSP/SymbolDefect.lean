import ACSP.SymbolSquares

/-! # The failure of bimultiplicativity depends only on square classes -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (z : BorelKernel (1 : Unit →* GroupSp I K))
local notation "S" => symbol i z

def defect (a b c : Kˣ) : Kernel.Circle := S a b + S a c - S a (b*c)

local notation "D" => defect i z

theorem defect_left (a b c : Kˣ) :
    D a b c = S a c + S b c - S (a*b) c := by
  rw [defect,eq_sub_of_add_eq' (symbol_cocycle i z a b c).symm]
  abel

theorem defect_swap (a b c : Kˣ) : D a b c = D b a c := by
  rw [defect_left,defect_left,mul_comm a b,add_comm]

theorem defect_flip (a b c : Kˣ) : D a b c = D a c b := by
  rw [defect,defect,mul_comm b c,add_comm]

theorem defect_cycle (a b c : Kˣ) : D a b c = D c a b := by
  rw [defect_flip,defect_swap]

theorem defect_square (a b c : Kˣ) : D a b (c^2) = 0 := by
  rw [defect_left,symbol_square,symbol_square,symbol_square]
  have e := defect_cycle i z a b c
  rw [defect_left,defect] at e
  calc
    _ = (S a c + S b c - S (a*b) c) - (S c a + S c b - S c (a*b)) := by abel
    _ = 0 := sub_eq_zero.mpr e

theorem defect_shift (a d : Kˣ) (hd : ∀ t, D a d t = 0) (b c : Kˣ) :
    D a (d*b) c = D a b c := by
  have e (t : Kˣ) : S a (d*t) = S a d + S a t := (sub_eq_zero.mp (hd t)).symm
  rw [defect,defect,mul_assoc,e,e]
  abel

theorem defect_sq_mul (a b c t : Kˣ) : D a (t^2*b) c = D a b c :=
  defect_shift i z a (t^2) (fun x => by rw [defect_flip,defect_square]) b c

theorem defect_sq_first (a b c t : Kˣ) : D (t^2*a) b c = D a b c := by
  rw [defect_swap,defect_sq_mul,defect_swap]

theorem defect_one_sub (a d : Kˣ) (hd : d.val = 1 - a.val) (b : Kˣ) : D a d b = 0 := by
  rw [defect,symbol_one_sub i z a d hd,← symbol_steinberg i z a b d hd,zero_add,sub_self]

end RankOne

end
end ACSP.Sp

