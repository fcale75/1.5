import ACSP.WeilPerfectLift

/-! Two extensions of the same group admit a common perfect group
surjecting onto the first if the first is perfect and the second
is central. -/
namespace ACSP.Cover
variable {G H B : Type} [Group G] [Group H] [Group B]

theorem common_perfect [Group.IsPerfect G] (p : G →* B) (q : H →* B)
    (onto : Function.Surjective q) (cen : q.ker ≤ Subgroup.center H) :
    ∃ (L : Type) (_ : Group L) (a : L →* G) (b : L →* H),
      Group.IsPerfect L ∧ Function.Surjective a ∧ ∀ l, p (a l) = q (b l) := by
  let S : Subgroup (G × H) := {
    carrier := {x | p x.1 = q x.2}
    one_mem' := (map_one p).trans (map_one q).symm
    mul_mem' := by
      intro x y hx hy
      change p (x.1*y.1) = q (x.2*y.2)
      rw [map_mul,map_mul,show p x.1 = q x.2 from hx, show p y.1 = q y.2 from hy]
    inv_mem' := by
      intro x hx
      change p x.1⁻¹ = q x.2⁻¹
      rw [map_inv,map_inv,show p x.1 = q x.2 from hx] }
  let a : S →* G := (MonoidHom.fst _ _).comp S.subtype
  let b : S →* H := (MonoidHom.snd _ _).comp S.subtype
  have sur : Function.Surjective a := by
    intro g
    obtain ⟨h,eq⟩ := onto (p g)
    exact ⟨⟨(g,h),eq.symm⟩,rfl⟩
  have central : a.ker ≤ Subgroup.center S := by
    intro x hx
    have e : x.val.1 = 1 := hx
    have k : q x.val.2 = 1 := (show p x.val.1 = q x.val.2 from x.property).symm.trans
      (by rw [e,map_one])
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Prod.ext (show y.val.1 * x.val.1 = x.val.1 * y.val.1 by
      rw [e,mul_one,one_mul]) (Subgroup.mem_center_iff.mp (cen k) y.val.2))
  obtain ⟨proj,perf⟩ := Theta.perfect_lift a sur central
  exact ⟨commutator S,inferInstance,a.comp (commutator S).subtype,
    b.comp (commutator S).subtype,perf,proj,fun l => l.val.property⟩

end ACSP.Cover
