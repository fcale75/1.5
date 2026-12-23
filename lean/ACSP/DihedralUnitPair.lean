import ACSP.DihedralTwoVectors

/-! # The two reflections and the common isotropic vector -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V}
namespace UnitPair
variable (P : H.UnitPair)

def e := P.first - P.second

theorem e_ne : P.e ≠ 0 := sub_ne_zero.mpr P.distinct

theorem reversed : H.h P.second P.first = 1 := by
  rw [H.symm P.first P.second,P.mixed,star_one]

theorem e_first : H.h P.e P.first = 0 := by
  rw [e,H.sub_left,P.left,P.reversed,sub_self]

theorem e_second : H.h P.e P.second = 0 := by
  rw [e,H.sub_left,P.mixed,P.right,sub_self]

theorem null : H.h P.e P.e = 0 := by
  conv => lhs; rhs; rw [e]
  rw [H.sub_right,P.e_first,P.e_second,sub_zero]

variable [CharZero D]

def s₀ : H.group := reflection (P.left.trans_ne one_ne_zero)
def s₁ : H.group := reflection (P.right.trans_ne one_ne_zero)
def U := P.s₁ * P.s₀

theorem unit_formula {w : V} (h : H.h w w = 1) (x : V) :
    (reflection (h.trans_ne one_ne_zero)).val x =
      x - (H.h x w * 2) • w := by
  change x - (H.h x w * (H.h w w / 2)⁻¹) • w = _
  rw [h,one_div,inv_inv]

theorem commutes {w : V} (h : H.h w w = 1) (g : H.group) (fix : g.val w = w) :
    Commute g (reflection (h.trans_ne one_ne_zero)) := by
  have eq (x : V) : H.h (g.val x) w = H.h x w := by
    simpa only [fix] using g.property x w
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change g.val ((reflection (h.trans_ne one_ne_zero)).val x) =
    (reflection (h.trans_ne one_ne_zero)).val (g.val x)
  rw [unit_formula h,unit_formula h,map_sub,map_smul,fix,eq]

theorem first_commutes (g : H.group) (fix : g.val P.first = P.first) : Commute g P.s₀ :=
  commutes P.left g fix

theorem second_commutes (g : H.group) (fix : g.val P.second = P.second) : Commute g P.s₁ :=
  commutes P.right g fix

end UnitPair

end
end ACSP.Hermitian.Form
