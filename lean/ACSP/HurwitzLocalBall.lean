import ACSP.HurwitzLocalOrigin

/-! # Translates within the support lattice preserve the bound -/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p
variable {c : ℚ_[p]ˣ} (R : Scale c)
variable {k : Type} [Field k] [CharP k 2] {ψ : ℚ_[p] → kˣ}
    (A : Base (PadicInt.subring p) ψ)
local notation "W" => Test k (Fin 3) ℚ_[p]
local notation "X" => Fin 3 → ℚ_[p]
local notation "Z" => Fin 3 → ℤ_[p]
local notation "Y" => Fin 3 → ZMod p

def latticePoint (x : X) : Prop := ∀ i, x i / R.s.val ∈ O

theorem point_mem (z : Z) : latticePoint R (point R z) := by
  intro i
  rw [point,mul_div_cancel_left₀ _ R.s.ne_zero]
  exact (z i).property

theorem lattice_add {x y : X} (hx : latticePoint R x) (hy : latticePoint R y) :
    latticePoint R (x+y) := by
  intro i
  rw [Pi.add_apply,add_div]
  exact (PadicInt.subring p).add_mem (hx i) (hy i)

theorem lattice_neg (x : X) : latticePoint R (-x) ↔ latticePoint R x := by
  simp [latticePoint,neg_div]

theorem point_sub (z w : Z) : point R (z-w) = point R z - point R w := by
  funext i
  simp [point,mul_sub]

theorem residue_sub (z w : Z) : residue (z-w) = residue z - residue w := by
  funext i
  simp [residue]

omit [CharP k 2] in
theorem translate_bound {f : W} (h : Bound R f) {v : X} (hv : latticePoint R v) :
    Bound R (translate A c v f) := by
  intro x hx
  rw [translate_val] at hx
  have t := lattice_add R (x := x-v) (h _ hx) hv
  rw [sub_add_cancel] at t
  exact t

end
end ACSP.Hurwitz.LocalModel
