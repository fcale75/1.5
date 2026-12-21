import ACSP.UnitSymbol

/-! # The symbol with a uniformizer factors through the residue field -/
namespace ACSP.Sp.RankOne
open Picard Picard.Sim IsLocalRing Kernel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [Fintype I] [DecidableEq I] (i : I)
    [MeasurableSpace (GroupSp I ℚ_[p])] (z : BorelKernel (1 : Unit →* GroupSp I ℚ_[p]))
local notation "S" => symbol i z
local notation "U" => units p
local notation "P" => primeUnit p

variable [BorelSpace (GroupSp I ℚ_[p])]

theorem principal_first (hp : p ≠ 2) (a : ℤ_[p]ˣ) {x : ℤ_[p]}
    (hx : IsUnit x) (e : 1 - a.val = (p:ℤ_[p])*x) : S P (U a) = 0 := by
  have f : (U a).val = 1 - (P * U hx.unit).val := by
    rw [Units.val_mul]
    change (a.val : ℚ_[p]) = 1 - (p:ℚ_[p])*(hx.unit.val : ℚ_[p])
    rw [hx.unit_spec,← PadicInt.coe_natCast,← PadicInt.coe_mul,← e,PadicInt.coe_sub,
      PadicInt.coe_one,sub_sub_cancel]
  have h := symbol_one_sub i z _ _ f
  rwa [symbol_mul_left i z hp,symbol_units i z hp,add_zero] at h

theorem principal_symbol (hp : p ≠ 2) (a : ℤ_[p]ˣ) (h : PadicInt.toZMod a.val = 1) :
    S P (U a) = 0 := by
  obtain ⟨x,hx⟩ := residue_divisible (1-a.val) (by rw [map_sub,map_one,h,sub_self])
  by_cases e : IsUnit x
  · exact principal_first i z hp a e hx
  have small : PadicInt.toZMod x = 0 := by
    by_contra ne
    exact e (residue_unit _ ne)
  have u : IsUnit (1-(p:ℤ_[p])) := residue_unit _ (by
    rw [map_sub,map_natCast,ZMod.natCast_self,map_one,sub_zero]
    exact one_ne_zero)
  have v : IsUnit (x+a.val) := residue_unit _ (by rw [map_add,small,h,zero_add]; exact one_ne_zero)
  have l := principal_first i z hp u.unit isUnit_one (by rw [u.unit_spec,sub_sub_cancel,mul_one])
  have r := principal_first i z hp (a*u.unit) v (by
    rw [Units.val_mul,u.unit_spec]
    linear_combination hx)
  rwa [map_mul,symbol_mul_right i z hp,l,add_zero] at r

theorem same_residue (hp : p ≠ 2) (a b : ℤ_[p]ˣ)
    (e : PadicInt.toZMod a.val = PadicInt.toZMod b.val) :
    S P (U a) = S P (U b) := by
  have h := principal_symbol i z hp (a/b) (by
    rw [div_eq_mul_inv,Units.val_mul,map_mul,e,← map_mul,Units.mul_inv,map_one])
  calc
    _ = S P (U ((a/b)*b)) := by rw [div_mul_cancel]
    _ = _ := by rw [map_mul,symbol_mul_right i z hp,h,zero_add]

theorem residue_order (hp : p ≠ 2) (a : ℤ_[p]ˣ) :
    (p-1) • S P (U a) = 0 := by
  rw [← symbol_pow i z hp,← map_pow]
  apply principal_symbol i z hp
  rw [Units.val_pow_eq_pow_val,map_pow]
  exact ZMod.pow_card_sub_one_eq_one (a.isUnit.map PadicInt.toZMod).ne_zero

end
end ACSP.Sp.RankOne

