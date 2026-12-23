import ACSP.HurwitzLocalDetection

/-! # The unramified square classes give trivial coordinates -/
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

def atOrigin : W →ₗ[k] k where
  toFun f := f.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem origin_even (g : GroupSp (Fin 3) P) (f : W)
    (hf : ∀ x, f.val (-x) = f.val x) : atOrigin (A.Ω c g f) = atOrigin f :=
  (A.covariance (0:Fin 3) c).origin (A.nt (mul_ne_zero two_ne_zero c.ne_zero))
    (A.indicator (Fin 3)).one (A.indicator (Fin 3)).reflect g f hf

theorem origin_fixed (hd : R.d = 1) (g : GroupSp (Fin 3) P) {f : W} (h : AtLevel A c f) :
    atOrigin (A.Ω c g f) = atOrigin f :=
  origin_even A g f (unit_even R A hd h)

theorem origin_detects (hd : R.d = 1) {f : W} (h : AtLevel A c f) (hf : f ≠ 0) :
    atOrigin f ≠ 0 := by
  intro e
  apply detect R A h hf
  funext y
  change f.val (point R (represent y)) = 0
  refine (unit_value R A hd h _ ?_).trans e
  intro i
  rw [point,mul_div_cancel_left₀ _ R.s.ne_zero]
  exact (represent y i).property

end
end ACSP.Hurwitz.LocalModel
