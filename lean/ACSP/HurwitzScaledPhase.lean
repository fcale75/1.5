import ACSP.HurwitzFiniteExchange

/-! # The factor of two in passing from the local shear to the finite shear -/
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

theorem phase_half (hd : R.d = p) (two : (2 : ZMod p) ≠ 0) (z : ℤ_[p]) :
    (D.ψ (c.val*R.s.val^2*z) : k) = (character R D (PadicInt.toZMod z / 2) : k) := by
  have sq : (D.ψ (c.val*R.s.val^2*z) : k)^2 =
      (character R D (PadicInt.toZMod z / 2) : k)^2 := by
    conv_lhs => rw [pow_two,← Units.val_mul,← D.cond.add]
    conv_rhs => rw [pow_two,← Units.val_mul,← character_add]
    rw [
      ← two_mul,← two_mul,mul_div_cancel₀ _ two,← phase_residue R D hd]
    congr 2
    ring
  simpa only [CharTwo.neg_eq,or_self] using sq_eq_sq_iff_eq_or_eq_neg.mp sq

local notation "M" => Matrix (Fin 3) (Fin 3) ℤ_[p]

theorem scaled_mul (B : M) (x : Z) :
    (B.map PadicInt.Coe.ringHom *ᵥ point R x) = point R (B *ᵥ x) := by
  show B.map PadicInt.Coe.ringHom *ᵥ (R.s.val • (PadicInt.Coe.ringHom ∘ x)) = _
  rw [mulVec_smul]
  funext i
  rw [Pi.smul_apply,← RingHom.map_mulVec]
  rfl

theorem residue_mul (B : M) (x : Z) :
    (B.map PadicInt.toZMod *ᵥ residue x) = residue (B *ᵥ x) := by
  funext i
  exact (PadicInt.toZMod.map_mulVec B x i).symm

theorem quadratic_phase (hd : R.d = p) (two : (2 : ZMod p) ≠ 0) (B : M) (x : Z) :
    (D.ψ (c.val * (point R x ⬝ᵥ B.map PadicInt.Coe.ringHom *ᵥ point R x)) : k) =
      (character R D (quadratic (B.map PadicInt.toZMod) (residue x)) : k) := by
  rw [scaled_mul,dot_scaled,← mul_assoc,phase_half R D hd two,quadratic,residue_mul,
    RingHom.map_dotProduct]
  rfl

end
end ACSP.Hurwitz.LocalModel
