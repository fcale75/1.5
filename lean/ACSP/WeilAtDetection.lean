import ACSP.OddInjection

/-!
# The Weil representation at the place where the class is detected

A nonzero value on the image of 1 + J forces injectivity before
restriction. If projection killed any nonzero submodule, it would
kill all differences of the spherical vector. These differences
would then be fixed already before projection. Applying a shear twice
contradicts separation of the origin from a nearby point.
-/
namespace ACSP.OddTower
open Kernel Filter Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {E A k G Y : Type} [Group E] [Group A] [Field k] [TopologicalSpace E]
    [IsTopologicalGroup E] [Group G] [AddCommGroup Y] [Module k Y]
    {p : E →* A} {U : Subgroup A} {j : G →* A} {ω : G →* Y ≃ₗ[k] Y}
    {T : Y →ₗ[k] V (U.comap p) k}


namespace Compatible
variable (h : Compatible j ω T)
variable {P X : Type} [Field P] [AddCommGroup X] [Module P X]
    [TopologicalSpace X] [NeBot (𝓝[≠] (0 : X))] [CharP k 2] [Group.IsPerfect G]
    (M : Weil.Model P X ω) {φ : Y}


omit [CharP k 2] [Group.IsPerfect G] in
theorem moved_difference (one : M.val φ 0 = 1) :
    ∃ a, ω a (ω a φ - φ) ≠ ω a φ - φ := by
  have punct : ∀ᶠ x in 𝓝[≠] (0 : X), x ≠ 0 := self_mem_nhdsWithin
  obtain ⟨x,nx,hx⟩ := (punct.and (((M.lc φ).eventually_eq 0).filter_mono
    nhdsWithin_le_nhds)).exists
  obtain ⟨a,m,_,ne,eq⟩ := M.shear x 0 nx (by simpa using nx)
  refine ⟨a,fun same => ne ?_⟩
  have fix (t : X) (ht : M.val φ t = 1) : m t = 1 := by
    have h := congrFun ((eq (ω a φ - φ)).symm.trans (congrArg M.val same)) t
    simp only [map_sub,eq,Pi.mul_apply,Pi.sub_apply,ht,mul_one] at h
    have sq : (m t - 1)^2 = 0 := by rw [pow_two,sub_mul,h,one_mul,sub_self]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp sq)
  exact (fix x (hx.trans one)).trans (fix 0 one).symm

include h in
theorem injective_at_detection (onto : Function.Surjective p)
    (one : M.val φ 0 = 1) (even : ω M.J φ = φ)
    (y : Y) (nonzero : T (M.difference y) ≠ 0) :
    Function.Injective ((project p U).comp T) := by
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    by_contra nz
    exact nonzero (LinearMap.mem_ker.mp
      (M.core_in _ nz (h.stable onto) (M.difference.mem_range_self y)))
  let F := (project p U).comp T
  have stable : Weil.Stable ω F.ker := by
    intro a y hy
    rw [LinearMap.mem_ker,show F (ω a y) = adelic k onto (ker_inner p) (j a) (F y)
      from h.acts onto a y,LinearMap.mem_ker.mp hy,map_zero]
  have : Group.IsPerfect j.range := Group.IsPerfect.ofSurjective
    (f := j.rangeRestrict) j.rangeRestrict_surjective
  apply LinearMap.ker_eq_bot.mp
  by_contra nz
  obtain ⟨a,ne⟩ := moved_difference M one
  let z := ω a φ - φ
  have zero : project (k := k) p U (T z) = 0 := LinearMap.mem_ker.mp
    (M.core_in _ nz stable (M.diff_ball even one a))
  obtain ⟨g,e⟩ := onto (j a)
  apply ne
  apply inj
  apply Subtype.ext
  funext x
  exact (h.equiv a g e z x).trans (fixed onto h.commute _ zero g ⟨a,e.symm⟩ x)

end Compatible
end
end ACSP.OddTower
