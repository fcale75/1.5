import ACSP.HurwitzFourierZero

/-! # The residue character on the scaled lattice -/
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

def character (a : ZMod p) : kˣ := D.ψ₀ (PadicInt.toZMod R.u.val * a)

omit [CharP k 2] in
theorem character_add (a b : ZMod p) :
    character R D (a+b) = character R D a * character R D b := by
  rw [character,mul_add,D.cond.plus]
  rfl

omit [CharP k 2] in
theorem character_nt : ∃ a, character R D a ≠ 1 := by
  obtain ⟨b,h⟩ := D.cond.nt
  have hu : PadicInt.toZMod R.u.val ≠ 0 := (R.u.isUnit.map PadicInt.toZMod).ne_zero
  refine ⟨b / PadicInt.toZMod R.u.val,?_⟩
  rw [character,mul_div_cancel₀ _ hu]
  exact h

def finiteWeil (two : (2 : ZMod p) ≠ 0) : Formulas (ZMod p) k :=
  Construction.model (character R D) (character_add R D) (character_nt R D)
    (by rw [ZMod.card]; exact (Fact.out : p.Prime).odd_of_ne_two D.odd_prime) two

omit [CharP k 2] in
theorem phase_residue (hd : R.d = p) (z : ℤ_[p]) :
    D.ψ (2*c.val * R.s.val^2 * z) = character R D (PadicInt.toZMod z) := by
  have r := R.relation
  rw [hd,PadicInt.coe_natCast] at r
  have e : 2*c.val * R.s.val^2 * z = (p:P)⁻¹ * ((R.u.val*z:ℤ_[p]):P) := by
    rw [PadicInt.coe_mul,← r]
    have nz := padic_nz p
    field_simp
  rw [e,character,← map_mul]
  have h := D.cond.induce (R.u.val*z)
  rw [Subring.coe_natCast] at h
  exact h

end
end ACSP.Hurwitz.LocalModel
