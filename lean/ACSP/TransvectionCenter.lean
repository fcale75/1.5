import ACSP.TransvectionKernel
import ACSP.DiagonalGeneration

/-!
# Normal subgroups of an isotropic quaternionic isometry group

In a proper quotient, a kernel element takes every isotropic x into
its perpendicular. Compare the transvections at x and g x on a vector
orthogonal to x to see that g x lies on the line of x. The quotient
is faithful on this group of transvections, so g centralizes it.
-/
namespace ACSP.Hermitian.Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {x y : V} {p q : D}

local notation "T" => transvection
variable [CharZero D] {G : Type} [Group G] (ρ : H.group →* G)
    (nd : Nondeg H) (factor : PureFactor D) (proper : ¬ All ρ.ker)
    {g : H.group} (hg : ρ g = 1)
omit [CharZero D] in
include hg in
theorem same (hx : H.h x x = 0) (hp : star p = -p) :
    ρ (T ((g.property x x).trans hx) hp) = ρ (T hx hp) := by
  rw [← conjugate,map_mul,map_mul,map_inv,hg,one_mul,inv_one,mul_one]

include nd factor proper hg in
theorem perpendicular (hx : H.h x x = 0) (v : V) (vx : H.h v x = 0) :
    H.h v (g.val x) = 0 := by
  by_contra ne
  have orth := orthogonal ρ nd factor proper hx hg
  have hz := (g.property x x).trans hx
  have vz : H.h ((H.h v (g.val x))⁻¹ • v) (g.val x) = 1 := by
    rw [H.mul,inv_mul_cancel₀ ne]
  obtain ⟨w,hw,wz,e⟩ := adjust hz vz
  have wx : H.h w x = 0 := by rw [e x orth,H.mul,vx,mul_zero]
  obtain ⟨p,np,hp,_⟩ := factor 1
  have h := compare ρ nd factor proper (same ρ hg hx hp) hw
  rw [fixed hx hp wx,act,wz,one_mul,H.add,H.mul,hw,reverse wz,zero_add,mul_one] at h
  exact np h

include nd factor proper hg in
theorem line (hx : H.h x x = 0) (nx : x ≠ 0) :
    ∃ a : D, g.val x = a • x := by
  obtain ⟨y,yx⟩ := partner nd nx
  refine ⟨H.h (g.val x) y,sub_eq_zero.mp (nd _ ?_)⟩
  intro v
  have e : H.h (v - H.h v x • y) x = 0 := by rw [H.sub_left,H.mul,yx,mul_one,sub_self]
  have h := perpendicular ρ nd factor proper hg hx _ e
  rw [H.sub_left,H.mul] at h
  rw [H.sub_right,H.mul_right,← H.symm]
  exact h

include nd factor proper hg in
theorem centralizes (hx : H.h x x = 0) (hp : star p = -p) :
    T hx hp * g = g * T hx hp := by
  by_cases nx : x = 0
  · have e : T hx hp = 1 := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro v
      rw [act,nx,smul_zero,add_zero]
      rfl
    rw [e,one_mul,mul_one]
  obtain ⟨a,ha⟩ := line ρ nd factor proper hg hx nx
  have hq : star (star a * p * a) = -(star a * p * a) := by
    rw [star_mul,star_mul,hp,star_star,neg_mul,mul_neg,mul_assoc]
  have e : T ((g.property x x).trans hx) hp = T hx hq := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    rw [act,act,ha,H.mul_right,← mul_smul,mul_assoc,mul_assoc,mul_assoc]
  have eq := same ρ hg hx hp
  rw [e] at eq
  have param := faithful ρ nd factor proper hx nx hq hp eq
  symm
  rw [← mul_inv_eq_iff_eq_mul,conjugate,e]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [act,act,param]

theorem normal {F I : Type} [Field F] [Algebra F D] [Fintype I] [DecidableEq I]
    (B : QuaternionModel F D) (d : I → Fˣ)
    (iso : ∃ z, (B.hermitian d).h z z = 0 ∧ z ≠ 0) :
    CentralOrFull (B.hermitian d).group := by
  intro N hN
  let π := QuotientGroup.mk' N
  have ker : π.ker = N := QuotientGroup.ker_mk' N
  by_cases all : All π.ker
  · exact Or.inr (ker ▸ generate iso all)
  left
  intro k hk
  have h : π k = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact hk)
  have top : Subgroup.centralizer {k} = ⊤ :=
    generate iso (fun _ hx _ hp => Subgroup.mem_centralizer_singleton_iff.mpr
      (centralizes π (nondeg B d) (pureFactor B) all h hx hp))
  apply Subgroup.mem_center_iff.mpr
  intro t
  exact Subgroup.mem_centralizer_singleton_iff.mp (by rw [top]; trivial)

end
end ACSP.Hermitian.Isotropic
