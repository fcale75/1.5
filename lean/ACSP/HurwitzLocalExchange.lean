import ACSP.HurwitzLocalSupport

/-! # Full Fourier exchange takes translations to modulations -/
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

def translate (c : ℚ_[p]ˣ) (v : X) : W ≃ₗ[k] W :=
  Sp.Parameter.S (A.lc (2*c.val)) (Sum.elim 0 v) 0

def modulate (c : ℚ_[p]ˣ) (u : X) : W ≃ₗ[k] W :=
  Sp.Parameter.S (A.lc (2*c.val)) (Sum.elim u 0) 0

omit [CharP k 2] in
theorem translate_val (v : X) (f : W) (x : X) :
    (translate A c v f).val x = f.val (x-v) := by
  rw [translate,apply_pair,zero_dotProduct,zero_add]
  simp

omit [CharP k 2] in
theorem modulate_val (u : X) (f : W) (x : X) :
    (modulate A c u f).val x = (ψ (2*c.val * (u ⬝ᵥ x)) : k) * f.val x := by
  rw [modulate,apply_pair,smul_zero,sub_zero,zero_add]
  rfl

abbrev fourier (c : ℚ_[p]ˣ) := A.Ω c (Sp.swap (Fin 3) 1)

theorem exchange_action (u v : X) :
    act (Sp.swap (Fin 3) (1:P)) (Sum.elim u v) = Sum.elim (-v) u := by
  simp [Sp.act,swap_matrix one_ne_zero,fromBlocks_mulVec,neg_mulVec]

theorem translate_fourier (v : X) (f : W) :
    fourier A c (translate A c v f) = modulate A c (-v) (fourier A c f) := by
  have e := A.covariance (0:Fin 3) c (Sp.swap (Fin 3) 1) (Sum.elim 0 v) 0
  rw [exchange_action] at e
  exact DFunLike.congr_fun e f

theorem modulate_fourier (v : X) (f : W) :
    fourier A c (modulate A c v f) = translate A c v (fourier A c f) := by
  have e := A.covariance (0:Fin 3) c (Sp.swap (Fin 3) 1) (Sum.elim v 0) 0
  rw [exchange_action,neg_zero] at e
  exact DFunLike.congr_fun e f

end
end ACSP.Hurwitz.LocalModel
