import ACSP.HurwitzTranslateSum

/-! # Finite summation at the origin, without a choice of Haar measure

The sum of the translates is even. Its value at zero is unchanged
by Fourier exchange, and after exchange every summand has the same
value there. The number of summands is odd.
-/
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

theorem translated_zero (v : X) (f : W) :
    atOrigin (fourier A c (translate A c v f)) = atOrigin (fourier A c f) := by
  rw [translate_fourier]
  change (modulate A c (-v) _).val 0 = _
  rw [modulate_val,dotProduct_zero,mul_zero,A.trivial _ (PadicInt.subring p).zero_mem,
    Units.val_one,one_mul]
  rfl

theorem fourier_zero (odd : Odd p) {f : W} (h : Bound R f)
    (g : Bound R (fourier A c f)) : (fourier A c f).val 0 = ∑ y, sample R f y := by
  have card : (Fintype.card (Fin 3 → ZMod p) : k) = 1 := by
    rw [Fintype.card_fun,ZMod.card]
    obtain ⟨m,e⟩ := (show Odd (p ^ Fintype.card (Fin 3)) from odd.pow)
    rw [e,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,zero_mul,zero_add,Nat.cast_one]
  have he : atOrigin (fourier A c (average R A f)) = atOrigin (fourier A c f) := by
    rw [average,map_sum,map_sum]
    simp_rw [translated_zero]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card,one_mul]
  change atOrigin (fourier A c f) = _
  rw [← he,fourier,origin_even A _ _ (average_even R A h g)]
  exact average_inside R A g 0 (by intro i; simp)

end
end ACSP.Hurwitz.LocalModel
