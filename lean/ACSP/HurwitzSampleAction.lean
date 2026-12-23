import ACSP.HurwitzScaledPhase

/-! # Integral shears and full Fourier exchange on the residue functions -/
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

local notation "M" => Matrix (Fin 3) (Fin 3) ℤ_[p]

def localShear (B : M) (h : B.IsSymm) :=
  upper (B.map PadicInt.Coe.ringHom) (h.map _)

def reducedShear (B : M) (h : B.IsSymm) :=
  upper (B.map PadicInt.toZMod) (h.map _)

theorem sample_shear (hd : R.d = p) (two : (2 : ZMod p) ≠ 0)
    (B : M) (h : B.IsSymm) (f : W) :
    sample R (D.base.Ω c (localShear B h) f) =
      (finiteWeil R D two).Ω (reducedShear B h) (sample R f) := by
  funext x
  rw [reducedShear,(finiteWeil R D two).shear]
  change (D.base.action (0:Fin 3) c (localShear B h) f).val (point R (represent x)) = _
  rw [localShear,D.base.shear,quadratic_phase R D hd two,residue_represent]
  rfl

theorem sample_fourier (hd : R.d = p) (two : (2 : ZMod p) ≠ 0)
    {f : W} (hf : AtLevel D.base c f) :
    sample R (fourier D.base c f) =
      (finiteWeil R D two).Ω (Sp.swap (Fin 3) 1) (sample R f) := by
  have odd : Odd (Fintype.card (ZMod p)) := by
    rw [ZMod.card]
    exact (Fact.out : p.Prime).odd_of_ne_two D.odd_prime
  funext x
  rw [fourier_values R D hd hf,swap_formula _ odd two]
  rfl

end
end ACSP.Hurwitz.LocalModel
