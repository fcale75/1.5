import ACSP.RationalIsometry

/-!
# The point reflection

The operator depends only on the quaternionic line. Conjugation by
an isometry carries it to the point reflection in the image line.
These two identities give a formula for the commutator on every vector.
-/
namespace ACSP.Hermitian.Form
open scoped commutatorElement

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    (H : Form D V) {e w : V}

/-- Twice orthogonal projection minus the identity. -/
def flip (e x : V) := ((2:D) * (H.h x e * (H.h e e)⁻¹)) • e - x

variable {H}

theorem flip_scale (e x : V) {a : D} (na : a ≠ 0) :
    H.flip (a • e) x = H.flip e x := by
  unfold flip
  rw [H.mul_right,H.mul,H.mul_right,mul_inv_rev,mul_inv_rev,← mul_smul]
  simp only [mul_assoc,inv_mul_cancel₀ na,mul_one,mul_inv_cancel_left₀ (star_ne_zero.mpr na)]

theorem flip_transport (g : H.group) (e x : V) :
    g.val (H.flip e (g.val.symm x)) = H.flip (g.val e) x := by
  have pair := g.property (g.val.symm x) e
  rw [g.val.apply_symm_apply] at pair
  rw [flip,flip,map_sub,map_smul,g.val.apply_symm_apply,pair,g.property]

theorem flip_self (he : H.h e e ≠ 0) : H.flip e e = e := by
  rw [flip,mul_inv_cancel₀ he,mul_one,two_smul,add_sub_cancel_right]

theorem flip_perp {x : V} (hx : H.h x e = 0) : H.flip e x = -x := by
  rw [flip,hx,zero_mul,mul_zero,zero_smul,zero_sub]

variable [CharZero D]

def point (he : H.h e e ≠ 0) : H.group := by
  let r := (reflection he).val
  refine ⟨r.trans (LinearEquiv.neg D),?_⟩
  intro x y
  change H.h (-(r x)) (-(r y)) = _
  rw [← neg_one_smul D (r x),← neg_one_smul D (r y),H.mul,H.mul_right,star_neg,star_one,
    neg_one_mul,mul_neg_one,neg_neg]
  exact (reflection he).property x y

theorem point_apply (he : H.h e e ≠ 0) (x : V) : (point he).val x = H.flip e x := by
  change -(x - (H.h x e * (H.h e e / 2)⁻¹) • e) = _
  rw [neg_sub,flip,div_eq_mul_inv,mul_inv_rev,inv_inv,← mul_assoc,
    (Commute.ofNat_right (H.h x e) 2).eq,mul_assoc]

theorem point_inverse (he : H.h e e ≠ 0) (x : V) :
    (point he).val.symm x = H.flip e x := by
  apply (point he).val.injective
  rw [LinearEquiv.apply_symm_apply,flip,map_sub,map_smul,point_apply,flip_self he,point_apply,
    flip,sub_sub_cancel]

theorem commutator_apply (he : H.h e e ≠ 0) (g : H.group)
    {a : D} (na : a ≠ 0) (line : g.val e = a • w) (x : V) :
    (⁅g,point he⁆ : H.group).val x = H.flip w (H.flip e x) := by
  rw [commutatorElement_def]
  change g.val ((point he).val (g.val.symm ((point he).val.symm x))) = _
  rw [point_inverse,point_apply,flip_transport,line,flip_scale _ _ na]

end ACSP.Hermitian.Form
