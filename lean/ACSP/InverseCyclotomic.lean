import ACSP.InertiaCyclotomic
import ACSP.PadicCharacter
import ACSP.ComparisonAtTwo

/-! # The inverse Tate twist at a place above 2 -/
namespace ACSP.TwoLines
open OddDivision FiniteIdeles
noncomputable section
local notation "L" => PadicAlgCl 2

def integralInclusion : ℤ_[2] →+* order L :=
  (((algebraMap ℚ_[2] L).comp PadicInt.Coe.ringHom).codRestrict (order L) (by
    intro z
    change ‖algebraMap ℚ_[2] L (z : ℚ_[2])‖ ≤ 1
    rw [PadicAlgCl.norm_extends]
    exact z.property))

def inverseTate (K : Type) [Field K] : Galois K →* (order L)ˣ :=
  (Units.map integralInclusion.toMonoidHom).comp (cyclo K)⁻¹

variable {K : Type} [Field K]

theorem inverseTate_val (g : Galois K) :
    (inverseTate K g).val.val = ((cyclo₂ K g)⁻¹).val := by
  change algebraMap ℚ_[2] L (((cyclo K g)⁻¹).val : ℚ_[2]) = _
  change Units.val (Units.map ((algebraMap ℚ_[2] L).comp PadicInt.Coe.ringHom).toMonoidHom
    ((cyclo K g)⁻¹)) = _
  rw [map_inv]
  rfl

theorem inverseTate_mod (g : Galois K) :
    2 ∣ (inverseTate K g).val - 1 := by
  let u := (cyclo K g)⁻¹
  have nz := (u.isUnit.map PadicInt.toZMod).ne_zero
  have one : PadicInt.toZMod u.val = 1 :=
    (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ nz
  have dvd := Picard.residue_divisible (u.val - 1) (by rw [map_sub,one,map_one,sub_self])
  have h := map_dvd integralInclusion dvd
  rw [map_natCast,map_sub,map_one] at h
  exact h

end
end ACSP.TwoLines
