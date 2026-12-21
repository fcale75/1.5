import ACSP.TwoAxes
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Star
import Mathlib.Tactic.NormNum

/-!
# The rational isometry group and a displacement in a chosen direction

For a negative axis e and a positive unit vector u, compose the two
hyperplane reflections with normals e and e+r u. The displacement of e
perpendicular to itself is a nonzero multiple of u whenever r is nonzero
and the second normal is anisotropic. No differentiability is needed.
-/
namespace ACSP.Hermitian.Form
section
variable {D V : Type*} [Ring D] [StarRing D] [AddCommGroup V] [Module D V] (H : Form D V)

def group : Subgroup (V ≃ₗ[D] V) where
  carrier := {g | H.Preserves g}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb x y
    exact (ha _ _).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    have e := ha (a.symm x) (a.symm y)
    rw [a.apply_symm_apply,a.apply_symm_apply] at e
    exact e.symm

end

variable {D V : Type*} [DivisionRing D] [StarRing D] [CharZero D]
    [AddCommGroup V] [Module D V] (H : Form D V)

def perp (e : V) : V →ₗ[D] V := H.step e (H.h e e)⁻¹

variable {H} {e u : V}

omit [CharZero D] in
theorem perp_orthogonal (he : H.h e e ≠ 0) (x : V) : H.h (H.perp e x) e = 0 := by
  change H.h (x - (H.h x e * (H.h e e)⁻¹) • e) e = 0
  rw [H.sub_left,H.mul,mul_assoc,inv_mul_cancel₀ he,mul_one,sub_self]

omit [CharZero D] in
theorem perp_self (he : H.h e e ≠ 0) : H.perp e e = 0 := by
  change e - (H.h e e * (H.h e e)⁻¹) • e = 0
  rw [mul_inv_cancel₀ he,one_smul,sub_self]

omit [CharZero D] in
theorem perp_fixed (eu : H.h e u = 0) : H.perp e u = u := by
  change u - (H.h u e * (H.h e e)⁻¹) • e = u
  rw [H.symm e u,eu,star_zero,zero_mul,zero_smul,sub_zero]

theorem halfParameter (he : H.h e e ≠ 0) :
    H.Parameter e (H.h e e / 2) (H.h e e / 2)⁻¹ := by
  have nz := div_ne_zero he (two_ne_zero : (2:D) ≠ 0)
  refine ⟨?_,inv_mul_cancel₀ nz,mul_inv_cancel₀ nz⟩
  rw [div_eq_mul_inv,star_mul,star_inv₀,star_ofNat,← H.symm,
    (Commute.ofNat_left 2 (H.h e e)).inv_left₀.eq,← mul_add,
    ← two_mul,mul_inv_cancel₀ (two_ne_zero : (2:D) ≠ 0),mul_one]

def reflection (he : H.h e e ≠ 0) : H.group :=
  ⟨isometry (halfParameter he),preserves (halfParameter he)⟩

theorem reflected (he : H.h e e ≠ 0) : (reflection he).val e = -e := by
  change e - (H.h e e * (H.h e e / 2)⁻¹) • e = -e
  have c : H.h e e * (H.h e e / 2)⁻¹ = 2 := by
    rw [div_eq_mul_inv,mul_inv_rev,inv_inv,← mul_assoc,
      (Commute.ofNat_right (H.h e e) 2).eq,mul_assoc,mul_inv_cancel₀ he,mul_one]
  rw [c,two_smul]
  abel

theorem displacement_formula (he : H.h e e ≠ 0) (eu : H.h e u = 0) {r : D} (nr : r ≠ 0)
    (hw : H.h (e+r • u) (e+r • u) ≠ 0) :
    let c := H.h e e * (H.h (e+r • u) (e+r • u) / 2)⁻¹
    (c*r)⁻¹ • H.perp e ((reflection hw * (reflection he)⁻¹).val e) = u := by
  let c := H.h e e * (H.h (e+r • u) (e+r • u) / 2)⁻¹
  have nc : c ≠ 0 := mul_ne_zero he (inv_ne_zero (div_ne_zero hw two_ne_zero))
  have back : (reflection he).val.symm e = -e := by
    apply (reflection he).val.injective
    rw [LinearEquiv.apply_symm_apply,map_neg,reflected,neg_neg]
  change (c*r)⁻¹ • H.perp e ((reflection hw).val ((reflection he).val.symm e)) = u
  rw [back,map_neg]
  change (c*r)⁻¹ • H.perp e (-(e - (H.h e (e + r • u) *
    (H.h (e+r • u) (e+r • u) / 2)⁻¹) • (e+r • u))) = u
  rw [H.add_right,H.mul_right,eu,zero_mul,add_zero]
  change (c*r)⁻¹ • H.perp e (-(e - c • (e+r • u))) = u
  rw [map_neg,map_sub,map_smul,map_add,map_smul,perp_self he,perp_fixed eu,
    zero_add,zero_sub,neg_neg,← mul_smul,← mul_smul,mul_assoc,inv_mul_cancel₀ (mul_ne_zero nc nr),one_smul]

theorem displacement (he : H.h e e ≠ 0) (eu : H.h e u = 0) {r : D} (nr : r ≠ 0)
    (hw : H.h (e+r • u) (e+r • u) ≠ 0) :
    ∃ b : D, b ≠ 0 ∧ b • H.perp e ((reflection hw * (reflection he)⁻¹).val e) = u := by
  let c := H.h e e * (H.h (e+r • u) (e+r • u) / 2)⁻¹
  have nc : c ≠ 0 := mul_ne_zero he (inv_ne_zero (div_ne_zero hw two_ne_zero))
  exact ⟨(c*r)⁻¹,inv_ne_zero (mul_ne_zero nc nr),displacement_formula he eu nr hw⟩

end ACSP.Hermitian.Form
