import ACSP.HurwitzOrbitIndex

/-! # Consistency of signed inputs and transformed positions -/
namespace ACSP.Hurwitz.FiniteModel
open Formula Matrix
noncomputable section
variable {p : ℕ} (hp : p = 3 ∨ p = 5)

theorem neg_in_box [NeZero p] (u : Point) : InBox p (Formula.neg p u) :=
  ⟨Nat.mod_lt _ (NeZero.pos p),Nat.mod_lt _ (NeZero.pos p),Nat.mod_lt _ (NeZero.pos p)⟩

theorem vector_neg {u : Point} (hu : InBox p u) :
    vectorOfPoint p (Formula.neg p u) = -vectorOfPoint p u := by
  funext i
  fin_cases i <;> simp [vectorOfPoint,Formula.neg,ZMod.natCast_mod,Nat.cast_sub hu.1.le,
    Nat.cast_sub hu.2.1.le,Nat.cast_sub hu.2.2.le]

include hp in
theorem output_in_box (w : Bool) {u : Point} (hu : InBox p u) (v : Point) :
    InBox p (transform p w u v).1 := by
  have hz := hu.2.2
  rcases hp with rfl|rfl <;> cases w <;> simp [InBox,transform] <;> omega

open Sp
variable [Fact p.Prime]

def MatchesTransform (w : Bool) (g : GroupSp (Fin 3) (ZMod p)) : Prop :=
  ∀ u v : Point, InBox p u → InBox p v →
    outputPair g (vectorOfPoint p u) (vectorOfPoint p v) =
      (vectorOfPoint p (transform p w u v).1,vectorOfPoint p (transform p w u v).2)

end
end ACSP.Hurwitz.FiniteModel
