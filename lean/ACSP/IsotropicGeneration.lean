import ACSP.IsotropicStabilizer

/-!
# Factoring a one-dimensional change of an isometry

Choose an isotropic x paired nontrivially with the direction w.
The vectors x and g x span a hyperbolic plane containing w. Thus
g acts on that plane and fixes its perpendicular pointwise.
-/
namespace ACSP.Hermitian.Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {x y : V} {p q : D}

variable [CharZero D] {S : Subgroup H.group}

def All (S : Subgroup H.group) : Prop := ∀ x, ∀ hx : H.h x x = 0, Contains S hx

def stepGroup {w : V} {a c : D} (e : H.Parameter w a c) : H.group :=
  ⟨Form.isometry e,Form.preserves e⟩

omit [CharZero D] in
theorem step_apply {w : V} {a c : D} (e : H.Parameter w a c) (v : V) :
    (stepGroup e).val v = v - (H.h v w * c) • w := rfl

theorem step_mem (nd : Nondeg H) (factor : PureFactor D) (all : All S)
    (iso : ∃ z, H.h z z = 0 ∧ z ≠ 0) {w : V} {a c : D} (e : H.Parameter w a c) :
    stepGroup e ∈ S := by
  by_cases zw : w = 0
  · have one : stepGroup e = 1 := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro v
      rw [step_apply,zw,smul_zero,sub_zero]
      rfl
    rw [one]
    exact S.one_mem
  obtain ⟨z,hz,nz⟩ := iso
  obtain ⟨x,hx,xw⟩ := sees nd hz nz zw
  let g := stepGroup e
  let d := H.h x w * c
  have nd' : d ≠ 0 := mul_ne_zero xw (left_ne_zero_of_mul_eq_one e.left)
  have eq : g.val x = x - d • w := rfl
  let b := H.h (g.val x) x
  have nb : b ≠ 0 := by
    change H.h (g.val x) x ≠ 0
    rw [eq,H.sub_left,H.mul,H.symm x w,hx,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero nd' (star_ne_zero.mpr xw))
  let y := b⁻¹ • g.val x
  have hy : H.h y y = 0 := by
    unfold y
    rw [H.mul,H.mul_right,g.property,hx,zero_mul,mul_zero]
  have yx : H.h y x = 1 := by
    unfold y
    rw [H.mul]
    exact inv_mul_cancel₀ nb
  apply move_mem nd factor (all _ hx) (all _ hy) (reverse yx) _ nb
  · exact (smul_inv_smul₀ nb (g.val x)).symm
  intro v vx vy
  have vg : H.h v (g.val x) = 0 := by
    rw [show g.val x = b • y from (smul_inv_smul₀ nb _).symm,H.mul_right,vy,zero_mul]
  rw [eq,H.sub_right,H.mul_right,vx,zero_sub,neg_eq_zero] at vg
  have vw := (mul_eq_zero.mp vg).resolve_right (star_ne_zero.mpr nd')
  rw [step_apply,vw,zero_mul,zero_smul,sub_zero]

omit [CharZero D] in
theorem difference {u v : V} (len : H.h u u = H.h v v) (ne : H.h u (u-v) ≠ 0) :
    H.Parameter (u-v) (H.h u (u-v)) (H.h u (u-v))⁻¹ := by
  refine ⟨?_,inv_mul_cancel₀ ne,mul_inv_cancel₀ ne⟩
  rw [← H.symm,H.sub_left,H.sub_right,H.sub_left,H.sub_right,len]
  abel

theorem carry_one (nd : Nondeg H) (factor : PureFactor D) (all : All S)
    (iso : ∃ z, H.h z z = 0 ∧ z ≠ 0) {u v : V} (len : H.h u u = H.h v v)
    (nz : H.h v v ≠ 0) :
    ∃ g ∈ S, OnPair H u v g ∧ g.val u = v := by
  by_cases ne : H.h u (u-v) ≠ 0
  · let e := difference len ne
    refine ⟨_,step_mem nd factor all iso e,?_,?_⟩
    · intro z zu zv
      rw [step_apply,H.sub_right,zu,zv,sub_zero,zero_mul,zero_smul,sub_zero]
    rw [step_apply,mul_inv_cancel₀ ne,one_smul,sub_sub_cancel]
  have eq : H.h u v = H.h v v := by
    have e := not_ne_iff.mp ne
    rw [H.sub_right,len,sub_eq_zero] at e
    exact e.symm
  have norm : H.h (-v) (-v) = H.h v v := by
    rw [← neg_one_smul D v,H.mul,H.mul_right,star_neg,star_one]
    simp
  have good : H.h u (u - -v) ≠ 0 := by
    rw [sub_neg_eq_add,H.add_right,len,eq,← two_mul]
    exact mul_ne_zero two_ne_zero nz
  let e := difference (len.trans norm.symm) good
  refine ⟨Form.reflection nz * stepGroup e,
    S.mul_mem (step_mem nd factor all iso (Form.halfParameter nz))
      (step_mem nd factor all iso e),?_,?_⟩
  · intro z zu zv
    change (stepGroup (Form.halfParameter nz)).val ((stepGroup e).val z) = z
    rw [step_apply,step_apply,sub_neg_eq_add,H.add_right,zu,zv,add_zero,zero_mul,zero_smul,
      sub_zero,zv,zero_mul,zero_smul,sub_zero]
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,step_apply,mul_inv_cancel₀ good,one_smul,
    sub_sub_cancel,map_neg,Form.reflected,neg_neg]

end
end ACSP.Hermitian.Isotropic
