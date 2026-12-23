import ACSP.HurwitzResiduePhase

/-! # Fourier exchange in the scaled coordinates -/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p
variable {c : ℚ_[p]ˣ} (R : Scale c)
variable {k : Type} [Field k] [CharP k 2] (D : OddDivision.Parameters k p)
local notation "W" => Test k (Fin 3) ℚ_[p]
local notation "X" => Fin 3 → ℚ_[p]
local notation "Z" => Fin 3 → ℤ_[p]
local notation "Y" => Fin 3 → ZMod p
open FiniteModel

omit [CharP k 2] in
theorem dot_scaled (x y : Z) :
    point R x ⬝ᵥ point R y = R.s.val^2 * ((x ⬝ᵥ y : ℤ_[p]):P) := by
  rw [dotProduct,dotProduct,PadicInt.coe_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [point,point,PadicInt.coe_mul]
  ring

omit [CharP k 2] in
theorem dot_phase (hd : R.d = p) (x y : Z) :
    D.ψ (2*c.val * ((-point R x) ⬝ᵥ point R y)) =
      character R D (-(residue x ⬝ᵥ residue y)) := by
  have h := phase_residue R D hd (-(x ⬝ᵥ y))
  rw [map_neg,RingHom.map_dotProduct,PadicInt.coe_neg,mul_neg] at h
  rw [neg_dotProduct,dot_scaled,mul_neg,← mul_assoc]
  exact h

theorem modulated_bound {f : W} (h : Bound R f) (v : X) :
    Bound R (modulate D.base c v f) := by
  intro x hx
  rw [modulate_val] at hx
  exact h x (right_ne_zero_of_mul hx)

theorem fourier_values (hd : R.d = p) {f : W} (hf : AtLevel D.base c f) (x : Y) :
    sample R (fourier D.base c f) x =
      ∑ y, (character R D (-(x ⬝ᵥ y)) : k) * sample R f y := by
  let v := point R (represent x)
  have m := (lattice_neg R v).mpr (point_mem R (represent x))
  have b : Bound R (fourier D.base c (modulate D.base c (-v) f)) := by
    rw [modulate_fourier]
    exact translate_bound R D.base (support R D.base hf.2) m
  have e := fourier_zero R D.base ((Fact.out : p.Prime).odd_of_ne_two D.odd_prime)
    (modulated_bound R D (support R D.base hf.1) (-v)) b
  rw [modulate_fourier,translate_val,zero_sub,neg_neg] at e
  refine e.trans (Finset.sum_congr rfl ?_)
  intro y _
  change (modulate D.base c (-point R (represent x)) f).val (point R (represent y)) = _
  rw [modulate_val,dot_phase R D hd,residue_represent,residue_represent]
  rfl

end
end ACSP.Hurwitz.LocalModel
