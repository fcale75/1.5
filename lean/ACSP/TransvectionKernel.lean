import ACSP.IsotropicQuotient
import ACSP.IsotropicGeneration

/-! # Propagation from one isotropic line to all the others -/
namespace ACSP.Hermitian.Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {x y : V} {p q : D}

local notation "T" => transvection
variable [CharZero D] {G : Type} [Group G] (ρ : H.group →* G)
    {hx : H.h x x = 0} {hy : H.h y y = 0}

theorem propagate (factor : PureFactor D) (sx : Contains ρ.ker hx)
    (hy : H.h y y = 0) (xy : H.h x y ≠ 0) : Contains ρ.ker hy := by
  obtain ⟨p,np,hp,_⟩ := factor 1
  apply kill ρ factor hy (MonoidHom.mem_ker.mp (sx _ hp))
  rw [act,H.add,H.mul,hy,zero_add,H.symm x y]
  exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr xy) np) xy

theorem spread (nd : Nondeg H) (factor : PureFactor D) (sx : Contains ρ.ker hx)
    (nx : x ≠ 0) : All ρ.ker := by
  intro y hy
  by_cases ny : y = 0
  · intro p hp
    have e : T hy hp = 1 := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro v
      rw [act,ny,smul_zero,add_zero]
      rfl
    rw [e]
    exact ρ.ker.one_mem
  by_cases xy : H.h x y = 0
  · obtain ⟨z,hz,zx,zy⟩ := common nd hx nx ny xy
    exact propagate ρ factor (propagate ρ factor sx hz (by rw [reverse zx]; exact one_ne_zero))
      hy zy
  exact propagate ρ factor sx hy xy

/-- No element of the kernel can move an isotropic vector to a
nonorthogonal one unless every transvection is killed. -/
theorem orthogonal (nd : Nondeg H) (factor : PureFactor D) (proper : ¬ All ρ.ker)
    (hx : H.h x x = 0) {g : H.group} (hg : ρ g = 1) : H.h (g.val x) x = 0 := by
  by_contra ne
  have nx : x ≠ 0 := fun h => ne (by rw [h,zero_right])
  exact proper (spread ρ nd factor (kill ρ factor hx hg ne) nx)

theorem compare (nd : Nondeg H) (factor : PureFactor D) (proper : ¬ All ρ.ker)
    {g k : H.group} (eq : ρ g = ρ k) {v : V} (hv : H.h v v = 0) :
    H.h (g.val v) (k.val v) = 0 := by
  have one : ρ (g*k⁻¹) = 1 := by rw [map_mul,map_inv,eq,mul_inv_cancel]
  have h := orthogonal ρ nd factor proper ((k.property v v).trans hv) one
  change H.h (g.val (k.val.symm (k.val v))) _ = 0 at h
  rwa [LinearEquiv.symm_apply_apply] at h

theorem faithful (nd : Nondeg H) (factor : PureFactor D) (proper : ¬ All ρ.ker)
    (hx : H.h x x = 0) (nx : x ≠ 0) (hp : star p = -p) (hq : star q = -q)
    (eq : ρ (T hx hp) = ρ (T hx hq)) : p = q := by
  obtain ⟨v,vx⟩ := partner nd nx
  obtain ⟨w,hw,wx,_⟩ := adjust hx vx
  have h := compare ρ nd factor proper eq hw
  rw [act,act,wx,one_mul,one_mul,H.add,H.add_right,H.mul_right,H.mul,H.add_right,H.mul_right,
    hw,wx,reverse wx,hx,zero_mul,add_zero,one_mul,zero_add,mul_one,hq,add_comm,← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

end
end ACSP.Hermitian.Isotropic
