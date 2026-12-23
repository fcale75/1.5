import ACSP.DihedralUnitPair
import ACSP.IsotropicGeometry
import ACSP.NormalizedForm

/-! # A hyperbolic pair orthogonal to the first reflecting vector -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V}
namespace UnitPair
variable (P : H.UnitPair)
open Isotropic

structure Partner (z : V) : Prop where
  null : H.h z z = 0
  dual : H.h z P.e = 1
  perp : H.h z P.first = 0

variable [CharZero D]

theorem partner_exists (nd : Nondeg H) : ∃ z, P.Partner z := by
  obtain ⟨v,hv⟩ := partner nd P.e_ne
  let t := v - H.h v P.first • P.first
  have te : H.h t P.e = 1 := by
    unfold t
    rw [H.sub_left,H.mul,H.symm P.e P.first,P.e_first,
      star_zero,mul_zero,sub_zero,hv]
  have tf : H.h t P.first = 0 := by
    unfold t
    rw [H.sub_left,H.mul,P.left,mul_one,sub_self]
  obtain ⟨z,zz,ze,zf⟩ := adjust P.null te
  exact ⟨z,zz,ze,(zf P.first P.e_first).trans tf⟩

theorem s₀_e : P.s₀.val P.e = P.e := by
  rw [s₀,unit_formula P.left,P.e_first,zero_mul,zero_smul,sub_zero]

theorem s₀_first : P.s₀.val P.first = -P.first :=
  reflected _

theorem U_e : P.U.val P.e = P.e := by
  change P.s₁.val (P.s₀.val P.e) = _
  rw [P.s₀_e,s₁,unit_formula P.right,P.e_second,zero_mul,zero_smul,sub_zero]

theorem U_first : P.U.val P.first = P.first - (2 : D) • P.e := by
  change P.s₁.val (P.s₀.val P.first) = _
  rw [P.s₀_first,map_neg,s₁,unit_formula P.right,P.mixed,one_mul,e,smul_sub,two_smul,two_smul]
  abel

variable {P} {z : V}

theorem Partner.s₀_z (h : P.Partner z) : P.s₀.val z = z := by
  rw [s₀,unit_formula P.left,h.perp,zero_mul,zero_smul,sub_zero]

theorem Partner.U_z (h : P.Partner z) : P.U.val z = z + (2 : D) • P.first - (2 : D) • P.e := by
  have t := h.dual
  rw [e,H.sub_right,h.perp,zero_sub,neg_eq_iff_eq_neg] at t
  change P.s₁.val (P.s₀.val z) = _
  rw [h.s₀_z,s₁,unit_formula P.right,t,neg_one_mul,neg_smul,e,smul_sub]
  abel

end UnitPair

end
end ACSP.Hermitian.Form
