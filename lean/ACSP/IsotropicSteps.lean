import ACSP.RationalIsometry

/-!
# Transvections of a quaternionic Hermitian space

With the form linear in the first variable, add the vector
(h(v,x) p) x. Here x is isotropic and p is a pure quaternion.
-/
namespace ACSP.Hermitian.Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {x y : V} {p q : D}

theorem skew_inv (hp : star p = -p) : star p⁻¹ = -p⁻¹ := by
  rw [star_inv₀,hp,inv_neg]

open scoped Classical in
def transvection (hx : H.h x x = 0) (hp : star p = -p) : H.group :=
  if h : p = 0 then 1 else
  let a : H.Parameter x (-p⁻¹) (-p) :=
    ⟨by rw [hx,star_neg,skew_inv hp,neg_neg,neg_add_cancel],
      by rw [neg_mul_neg,mul_inv_cancel₀ h],by rw [neg_mul_neg,inv_mul_cancel₀ h]⟩
  ⟨Form.isometry a,Form.preserves a⟩

local notation "T" => transvection

theorem act (hx : H.h x x = 0) (hp : star p = -p) (v : V) :
    (T hx hp).val v = v + (H.h v x * p) • x := by
  unfold transvection
  split
  · subst p
    simp
  change v - (H.h v x * -p) • x = _
  rw [mul_neg,neg_smul,sub_neg_eq_add]

theorem fixed (hx : H.h x x = 0) (hp : star p = -p) {v : V} (orth : H.h v x = 0) :
    (T hx hp).val v = v := by rw [act,orth,zero_mul,zero_smul,add_zero]

theorem sum (hx : H.h x x = 0) (hp : star p = -p) (hq : star q = -q) :
    T hx hp * T hx hq = T hx (show star (p+q) = -(p+q) by rw [star_add,hp,hq,neg_add]) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,act,act,act,H.add,H.mul,hx,mul_zero,add_zero,
    mul_add,add_smul]
  abel

theorem commute (hx : H.h x x = 0) (hp : star p = -p) (hq : star q = -q) :
    Commute (T hx hp) (T hx hq) := by
  unfold Commute SemiconjBy
  rw [sum,sum]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [act,act,add_comm p q]

theorem scale (hx : H.h x x = 0) (hp : star p = -p) (a : D)
    (ha : H.h (a • x) (a • x) = 0) :
    T ha hp = T hx (show star (star a * p * a) = -(star a * p * a) by
      rw [star_mul,star_mul,hp,star_star,neg_mul,mul_neg,mul_assoc]) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [act,act,H.mul_right,← mul_smul,mul_assoc,mul_assoc,mul_assoc]

theorem conjugate (g : H.group) (hx : H.h x x = 0) (hp : star p = -p) :
    g * T hx hp * g⁻¹ = T ((g.property x x).trans hx) hp := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [Subgroup.coe_mul,Subgroup.coe_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,act,act,
    map_add,map_smul,g.property]

end
end ACSP.Hermitian.Isotropic
