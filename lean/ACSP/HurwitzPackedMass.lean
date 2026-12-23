import ACSP.HurwitzPackedTerm

/-! # The packed finite sums are Weil matrix entries -/
namespace ACSP.Hurwitz.FiniteModel
open Formula Matrix
noncomputable section
variable {p : ℕ} (hp : p = 3 ∨ p = 5)
open Sp
variable [Fact p.Prime] {k : Type} [Field k] [CharP k 2] (D : Formulas (ZMod p) k)
    (a : k) (poly : a^degree p = 1+a)
    (psi : (D.ψ 1 : k) = a^(if p = 3 then 1 else 3))
    {t : k} (tw : t = a^(if p = 3 then 1 else 5))
    {w : Bool} {g : GroupSp (Fin 3) (ZMod p)} (mat : MatchesTransform w g)

include hp poly psi tw mat

theorem packed_mass (j l : ℕ) (hl : l < orbitCount p) {u : Point} (hu : InBox p u) :
    entryDigit a (degree p) l (mass p w j u) =
      massEntry D g (t*a^j) (vectorOfPoint p u) (vectorOfPoint p (Formula.point p l)) := by
  rw [mass,entry_fold,massEntry]
  apply grid_sum hp
  intro i hi
  exact packed_term hp D a poly psi tw mat j l hl hu (grid_in_box hp i hi)

theorem packed_column (i : ℕ) (hi : i < orbitCount p * degree p) (l : ℕ)
    (hl : l < orbitCount p) :
    let s := t*a^(i%degree p)
    let u := vectorOfPoint p (Formula.point p (i/degree p))
    let y := vectorOfPoint p (Formula.point p l)
    (if i < degree p then massEntry D g s u y
      else massEntry D g s u y + massEntry D g s (-u) y) =
    entryDigit a (degree p) l (column p w i) := by
  have hd : 0 < degree p := by unfold degree; split <;> decide
  have hu := (representative_data hp _ ((Nat.div_lt_iff_lt_mul hd).mpr hi)).1
  unfold Formula.column
  dsimp only
  split
  · exact (packed_mass hp D a poly psi tw mat _ _ hl hu).symm
  rw [entry_add,packed_mass hp D a poly psi tw mat _ _ hl hu,
    packed_mass hp D a poly psi tw mat _ _ hl (neg_in_box _),vector_neg hu]

end
end ACSP.Hurwitz.FiniteModel
