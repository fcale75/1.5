import ACSP.IsotropicSteps
import ACSP.PureFactor

/-!
# Moving a vector in a hyperbolic plane by transvections

Two transvections send x to p y for any nonzero pure parameter p.
A return trip therefore sends x to any prescribed nonzero multiple
of x, by factoring the multiplier into two pure quaternions.
-/
namespace ACSP.Hermitian.Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {x y : V} {p q : D}

local notation "T" => transvection

def Contains (S : Subgroup H.group) (hx : H.h x x = 0) : Prop :=
  ∀ p : D, ∀ hp : star p = -p, T hx hp ∈ S

def OnPair (H : Form D V) (x y : V) (g : H.group) : Prop :=
  ∀ v, H.h v x = 0 → H.h v y = 0 → g.val v = v

variable {S : Subgroup H.group} {hx : H.h x x = 0} {hy : H.h y y = 0}

theorem reverse (xy : H.h x y = 1) : H.h y x = 1 := by rw [H.symm,xy,star_one]

theorem cross (sx : Contains S hx) (sy : Contains S hy)
    (xy : H.h x y = 1) (hp : star p = -p) (np : p ≠ 0) :
    ∃ g ∈ S, OnPair H x y g ∧ g.val x = p • y := by
  have hq : star (-p⁻¹) = -(-p⁻¹) := by rw [star_neg,skew_inv hp]
  refine ⟨T hx hq * T hy hp,S.mul_mem (sx _ hq) (sy _ hp),?_,?_⟩
  · intro v vx vy
    rw [Subgroup.coe_mul,LinearEquiv.mul_apply,fixed hy hp vy,fixed hx hq vx]
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,act,act,xy,one_mul,H.add,hx,H.mul,reverse xy,
    mul_one,zero_add,mul_neg,mul_inv_cancel₀ np,neg_smul,one_smul]
  abel

theorem dilate (factor : PureFactor D) (sx : Contains S hx) (sy : Contains S hy)
    (xy : H.h x y = 1) {a : D} (na : a ≠ 0) :
    ∃ g ∈ S, OnPair H x y g ∧ g.val x = a • x := by
  obtain ⟨p,np,hp,hpa⟩ := factor a
  obtain ⟨g,hg,fg,eg⟩ := cross sx sy xy (skew_inv hp) (inv_ne_zero np)
  obtain ⟨k,hk,fk,ek⟩ := cross sy sx (reverse xy) hpa (mul_ne_zero np na)
  refine ⟨k*g,S.mul_mem hk hg,?_,?_⟩
  · intro v vx vy
    rw [Subgroup.coe_mul,LinearEquiv.mul_apply,fg v vx vy,fk v vy vx]
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,eg,map_smul,ek,← mul_smul,inv_mul_cancel_left₀ np]

theorem move (factor : PureFactor D) (sx : Contains S hx) (sy : Contains S hy)
    (xy : H.h x y = 1) {a : D} (na : a ≠ 0) :
    ∃ g ∈ S, OnPair H x y g ∧ g.val x = a • y := by
  obtain ⟨p,np,hp,_⟩ := factor a
  obtain ⟨g,hg,fg,eg⟩ := dilate factor sx sy xy (mul_ne_zero na (inv_ne_zero np))
  obtain ⟨k,hk,fk,ek⟩ := cross sx sy xy hp np
  refine ⟨k*g,S.mul_mem hk hg,?_,?_⟩
  · intro v vx vy
    rw [Subgroup.coe_mul,LinearEquiv.mul_apply,fg v vx vy,fk v vx vy]
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,eg,map_smul,ek,← mul_smul,inv_mul_cancel_right₀ np]

end
end ACSP.Hermitian.Isotropic
