import ACSP.RankAtTwoPlaces

/-! # The split torus on a hyperbolic plane

The module is a left module. Hence the two coordinates are multiplied
on the right. Nothing in the construction requires division in D.
-/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [Ring D] [StarRing D] [AddCommGroup V] [Module D V]
    (H : Form D V) (x y : V)

def pairScale (a b : D) : V →ₗ[D] V where
  toFun z := z + (H.h z y * (a-1)) • x + (H.h z x * (b-1)) • y
  map_add' z w := by simp only [H.add,add_mul,add_smul]; abel
  map_smul' c z := by
    simp only [H.mul,smul_add,smul_smul,mul_assoc,RingHom.id_apply]

theorem pairScale_one (z : V) : H.pairScale x y 1 1 z = z := by
  simp [pairScale]

theorem pairScale_adjoint (a b : D) (z w : V) :
    H.h (H.pairScale x y a b z) w = H.h z (H.pairScale x y (star b) (star a) w) := by
  simp only [pairScale,LinearMap.coe_mk,AddHom.coe_mk,H.add,H.add_right,H.mul,H.mul_right,
    star_mul,star_sub,star_one,star_star,mul_assoc]
  rw [← H.symm,← H.symm,add_right_comm]

namespace HyperbolicPair
variable {H x y} (h : H.HyperbolicPair x y)
include h

theorem scale_coords (a b : D) (z : V) :
    H.h (H.pairScale x y a b z) y = H.h z y * a ∧
    H.h (H.pairScale x y a b z) x = H.h z x * b := by
  simp only [pairScale,LinearMap.coe_mk,AddHom.coe_mk,H.add,H.mul,h.1,h.2.1,h.2.2.1,h.2.2.2,
    mul_one,mul_zero,add_zero,mul_sub,add_sub_cancel,and_self]

theorem scale_mul (a b c d : D) (z : V) :
    H.pairScale x y a b (H.pairScale x y c d z) = H.pairScale x y (c*a) (d*b) z := by
  change H.pairScale x y c d z + (H.h (H.pairScale x y c d z) y * (a-1)) • x +
    (H.h (H.pairScale x y c d z) x * (b-1)) • y = _
  rw [(h.scale_coords c d z).1,(h.scale_coords c d z).2]
  have e (r s t : D) : r * (s*t - 1) = r * (s-1) + r * s * (t-1) := by noncomm_ring
  simp only [pairScale,LinearMap.coe_mk,AddHom.coe_mk]
  rw [e (H.h z y) c a,e (H.h z x) d b,add_smul,add_smul]
  abel

theorem scale_basis (a b : D) : H.pairScale x y a b x = a • x ∧
    H.pairScale x y a b y = b • y := by
  simp only [pairScale,LinearMap.coe_mk,AddHom.coe_mk,h.1,h.2.1,h.2.2.1,h.2.2.2,one_mul,
    zero_mul,zero_smul,add_zero,sub_smul,one_smul,add_sub_cancel,and_self]

theorem scale_inverse (a b : D) (ab : a*b = 1) (ba : b*a = 1) (z : V) :
    H.pairScale x y b a (H.pairScale x y a b z) = z := by
  rw [h.scale_mul,ab,ba,pairScale_one]

variable {R : Type} [CommRing R] [Algebra R D] (st : ∀ a : R, star (algebraMap R D a) = algebraMap R D a)

def scaleIsometry (u : Rˣ) : H.group :=
  let f := algebraMap R D
  let ab : f u.val * f u.inv = 1 := by rw [← map_mul,u.val_inv,map_one]
  let ba : f u.inv * f u.val = 1 := by rw [← map_mul,u.inv_val,map_one]
  ⟨LinearEquiv.ofLinearMap (H.pairScale x y (f u.val) (f u.inv)) (H.pairScale x y (f u.inv) (f u.val))
    (LinearMap.ext (h.scale_inverse _ _ ba ab)) (LinearMap.ext (h.scale_inverse _ _ ab ba)),by
    intro z w
    change H.h (H.pairScale x y (f u.val) (f u.inv) z) (H.pairScale x y (f u.val) (f u.inv) w) = _
    rw [pairScale_adjoint,st,st,h.scale_inverse _ _ ab ba]⟩

def torus : Rˣ →* H.group where
  toFun := h.scaleIsometry st
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro z
    change H.pairScale x y (algebraMap R D 1) (algebraMap R D 1) z = z
    rw [map_one,pairScale_one]
  map_mul' u v := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro z
    let f := algebraMap R D
    change H.pairScale x y (f (u.val*v.val)) (f (v.inv*u.inv)) z =
      H.pairScale x y (f u.val) (f u.inv) (H.pairScale x y (f v.val) (f v.inv) z)
    rw [h.scale_mul,mul_comm u.val,map_mul,map_mul]

end HyperbolicPair
end
end ACSP.Hermitian.Form
