import ACSP.HurwitzRanksFromComparison
import ACSP.PadicSquareParity
import ACSP.SplitOscillator

/-! # A choice of scale for each local Weil action

In the coordinate x = s·y, the phase of a shear is the quadratic
form in y multiplied by u/(2d), with u a unit and d either 1 or p.
-/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p

structure Scale (c : ℚ_[p]ˣ) where
  s : ℚ_[p]ˣ
  d : ℤ_[p]
  u : ℤ_[p]ˣ
  depth : d = 1 ∨ d = p
  relation : 2 * c.val * s.val^2 * (d : P) = (u.val : P)

theorem scale_exists (c : ℚ_[p]ˣ) : Nonempty (Scale c) := by
  let a := (Base.twice c)⁻¹
  have h : ∃ (s : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (d : ℤ_[p]),
      (d = 1 ∨ d = p) ∧ a.val = (d:P) * (s.val^2 * (u.val:P)) := by
    by_cases e : RankOne.evenOrder a
    · obtain ⟨s,u,eq⟩ := e
      refine ⟨s,u,1,Or.inl rfl,?_⟩
      rw [PadicInt.coe_one,one_mul,eq,Units.val_mul,Units.val_pow_eq_pow_val]
      rfl
    obtain ⟨s,u,eq⟩ := RankOne.odd_decomposition a e
    refine ⟨s,u,p,Or.inr rfl,?_⟩
    rw [PadicInt.coe_natCast,eq,Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val]
    rfl
  obtain ⟨s,u,d,hd,e⟩ := h
  refine ⟨s,d,u⁻¹,hd,?_⟩
  apply mul_right_cancel₀ (PadicInt.coe_ne_zero.mpr u.ne_zero)
  rw [← PadicInt.coe_mul,Units.inv_mul,PadicInt.coe_one]
  calc
    _ = (Base.twice c).val * ((d:P)*(s.val^2*(u.val:P))) := by
      change _ = (2*c.val) * _
      ring
    _ = 1 := by rw [← e]; exact Units.val_inv _

end
end ACSP.Hurwitz.LocalModel
