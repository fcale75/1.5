import ACSP.HurwitzLocalBall

/-! # Summing a function over translations by representatives of the residue space -/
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

def average (f : W) : W := ∑ y : Y, translate A c (point R (represent y)) f

omit [CharP k 2] in
theorem average_val (f : W) (x : X) :
    (average R A f).val x = ∑ y : Y, f.val (x - point R (represent y)) := by
  simp [average,Finset.sum_apply,translate_val]

theorem average_inside {f : W} (h : Bound R (fourier A c f)) (x : X)
    (hx : latticePoint R x) : (average R A f).val x = ∑ y, sample R f y := by
  obtain ⟨z,rfl⟩ := exists_point R x hx
  rw [average_val]
  apply Fintype.sum_equiv (Equiv.subLeft (residue z))
  intro y
  rw [← point_sub,← sample_point R A h,residue_sub,residue_represent]
  rfl

omit [CharP k 2] in
theorem average_outside {f : W} (h : Bound R f) (x : X) (hx : ¬latticePoint R x) :
    (average R A f).val x = 0 := by
  rw [average_val]
  apply Finset.sum_eq_zero
  intro y _
  by_contra hn
  apply hx
  have t := lattice_add R (x := x - point R (represent y)) (h _ hn)
    (point_mem R (represent y))
  rw [sub_add_cancel] at t
  exact t

theorem average_even {f : W} (h : Bound R f) (g : Bound R (fourier A c f)) (x : X) :
    (average R A f).val (-x) = (average R A f).val x := by
  by_cases hx : latticePoint R x
  · rw [average_inside R A g _ ((lattice_neg R x).mpr hx),average_inside R A g _ hx]
  rw [average_outside R A h _ (mt (lattice_neg R x).mp hx),average_outside R A h _ hx]

end
end ACSP.Hurwitz.LocalModel
