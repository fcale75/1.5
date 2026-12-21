import ACSP.IsotropicPair
import ACSP.NormalSubgroups

/-!
# Killing the transvections on one isotropic line

If a kernel element moves x to a nonorthogonal vector, the two
opposite groups of transvections have the same image. In particular
the dilation by 2 centralizes that image. It acts on parameters by 4,
so all parameters vanish in the quotient.
-/
namespace ACSP.Hermitian.Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {x y : V} {p q : D}

local notation "T" => transvection
variable {G : Type} [Group G] (ρ : H.group →* G)

theorem third [CharZero D] (hp : star p = -p) :
    ∃ q : D, star q = -q ∧ star (2 : D) * q * 2 = p + q := by
  refine ⟨p / 3,?_,?_⟩
  · rw [div_eq_mul_inv,star_mul,star_inv₀,star_ofNat,hp,mul_neg,
      (Commute.ofNat_left 3 p).inv_left₀.eq]
  let q := p / 3
  have eq : q * 3 = p := div_mul_cancel₀ p (by norm_num)
  change star (2 : D) * q * 2 = p + q
  rw [star_ofNat,← eq]
  noncomm_ring

theorem kill [CharZero D] (factor : PureFactor D) (hx : H.h x x = 0)
    {g : H.group} (hg : ρ g = 1) (moves : H.h (g.val x) x ≠ 0) : Contains ρ.ker hx := by
  intro p hp
  obtain ⟨q,hq,eq⟩ := third hp
  let C := (Subgroup.centralizer {ρ (T hx hq)}).comap ρ
  have cx : Contains C hx := by
    intro r hr
    exact Subgroup.mem_centralizer_singleton_iff.mpr ((commute hx hr hq).map ρ).eq
  let b := (H.h (g.val x) x)⁻¹
  let y := b • g.val x
  have hy : H.h y y = 0 := by
    unfold y
    rw [H.mul,H.mul_right,g.property,hx,zero_mul,mul_zero]
  have yx : H.h y x = 1 := by
    unfold y b
    rw [H.mul,inv_mul_cancel₀ moves]
  have cy : Contains C hy := by
    intro r hr
    have s : star (star b * r * b) = -(star b * r * b) := by
      rw [star_mul,star_mul,hr,star_star,neg_mul,mul_neg,mul_assoc]
    have e : T hy hr = g * T hx s * g⁻¹ := by
      rw [conjugate]
      exact scale ((g.property x x).trans hx) hr b hy
    change ρ (T hy hr) ∈ Subgroup.centralizer {ρ (T hx hq)}
    rw [e,map_mul,map_mul,map_inv,hg,inv_one,one_mul,mul_one]
    exact cx _ s
  obtain ⟨k,hk,_,ek⟩ := dilate factor cx cy (reverse yx) (two_ne_zero : (2 : D) ≠ 0)
  have e : k * T hx hq * k⁻¹ = T hx hp * T hx hq := by
    rw [conjugate,sum]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    rw [act,act,ek,H.mul_right,← mul_smul,← eq,mul_assoc,mul_assoc,mul_assoc]
  have comm : ρ k * ρ (T hx hq) = ρ (T hx hq) * ρ k :=
    Subgroup.mem_centralizer_singleton_iff.mp hk
  apply MonoidHom.mem_ker.mpr
  apply mul_right_cancel (b := ρ (T hx hq))
  rw [one_mul,← map_mul,← e,map_mul,map_mul,map_inv,comm,mul_inv_cancel_right]

end
end ACSP.Hermitian.Isotropic
