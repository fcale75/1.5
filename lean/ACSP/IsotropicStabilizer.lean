import ACSP.IsotropicGeometry

/-! # The stabilizer of a vector inside its hyperbolic plane -/
namespace ACSP.Hermitian.Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {x y : V} {p q : D}

variable {S : Subgroup H.group} {hx : H.h x x = 0} {hy : H.h y y = 0}

theorem fix_pair (nd : Nondeg H) (sx : Contains S hx) (hy : H.h y y = 0)
    (xy : H.h x y = 1) {g : H.group} (support : OnPair H x y g) (fix : g.val x = x) :
    g ∈ S := by
  let a := H.h (g.val y) y
  have gy : g.val y = y + a • x := by
    have gone : H.h (g.val y) x = 1 := by
      simpa only [fix,reverse xy] using g.property y x
    have ax : H.h x (g.val y - (y + a • x)) = 0 := by
      rw [H.sub_right,H.add_right,H.mul_right,hx,zero_mul,add_zero,xy,reverse gone,sub_self]
    have ay : H.h y (g.val y - (y + a • x)) = 0 := by
      rw [H.sub_right,H.add_right,H.mul_right,hy,zero_add,reverse xy,one_mul,H.symm (g.val y)]
      exact sub_self _
    apply sub_eq_zero.mp
    apply nd
    intro v
    obtain ⟨w,wx,wy,e⟩ := decompose hx hy xy v
    have wg := g.property w y
    rw [support w wx wy,wy] at wg
    conv_lhs => lhs; rw [e]
    rw [H.add,H.add,H.mul,H.mul,ax,ay,mul_zero,mul_zero,add_zero,add_zero,H.sub_right,
      H.add_right,H.mul_right,wx,wy,wg,zero_mul,add_zero,sub_self]
  have hp : star a = -a := by
    have eq := g.property y y
    rw [gy,H.add,H.add_right,H.mul_right,H.mul,H.add_right,H.mul_right,hx,hy,xy,reverse xy,
      one_mul,zero_add,zero_mul,add_zero,mul_one] at eq
    exact eq_neg_of_add_eq_zero_left eq
  suffices g = transvection hx hp by rw [this]; exact sx _ hp
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  obtain ⟨w,wx,wy,e⟩ := decompose hx hy xy v
  rw [e,map_add,map_add,map_smul,map_smul,support w wx wy,fix,gy,
    map_add,map_add,map_smul,map_smul,fixed hx hp wx,fixed hx hp hx,act,reverse xy,one_mul]

theorem move_mem (nd : Nondeg H) (factor : PureFactor D)
    (sx : Contains S hx) (sy : Contains S hy) (xy : H.h x y = 1)
    {g : H.group} (support : OnPair H x y g) {a : D} (na : a ≠ 0)
    (gx : g.val x = a • y) : g ∈ S := by
  obtain ⟨k,hk,fk,ek⟩ := move factor sx sy xy na
  have h : k⁻¹ * g ∈ S := by
    apply fix_pair nd sx hy xy
    · intro v vx vy
      change k.val.symm (g.val v) = v
      rw [support v vx vy,LinearEquiv.symm_apply_eq,fk v vx vy]
    change k.val.symm (g.val x) = x
    rw [LinearEquiv.symm_apply_eq,gx,ek]
  simpa using S.mul_mem hk h

end
end ACSP.Hermitian.Isotropic
