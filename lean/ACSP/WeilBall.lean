import ACSP.WeilCore

/-!
# The spherical vector and the size of the full local space

An upper shear separates the origin from any nearby nonzero point.
It therefore moves a function with value one at the origin. The
same observation rules out a finite basis since the basis functions
would all be constant on some common neighbourhood of zero.
-/
namespace ACSP.Weil.Model
open Filter Topology
noncomputable section
variable {k P X G Y : Type} [Field k] [Field P] [AddCommGroup X] [Module P X]
    [TopologicalSpace X] [Group G] [AddCommGroup Y] [Module k Y]
    {ω : G →* Y ≃ₗ[k] Y} (M : Model P X ω) {φ : Y}
    [NeBot (𝓝[≠] (0 : X))]

omit [NeBot (𝓝[≠] (0 : X))] in
theorem separates (one : M.val φ 0 = 1) {x : X} (nx : x ≠ 0) (hx : M.val φ x = 1) :
    ∃ g, M.val (ω g φ) x ≠ M.val (ω g φ) 0 := by
  obtain ⟨g,m,_,ne,eq⟩ := M.shear x 0 nx (by simpa using nx)
  exact ⟨g,by simpa [eq,one,hx] using ne⟩

theorem moves (one : M.val φ 0 = 1) : ∃ g, ω g φ ≠ φ := by
  have punct : ∀ᶠ x in 𝓝[≠] (0 : X), x ≠ 0 := self_mem_nhdsWithin
  obtain ⟨x,nx,hx⟩ := (punct.and (((M.lc φ).eventually_eq 0).filter_mono
    nhdsWithin_le_nhds)).exists
  obtain ⟨g,hg⟩ := M.separates one nx (hx.trans one)
  exact ⟨g,fun eq => hg (eq.symm ▸ hx)⟩

theorem infinite_dimensional (one : M.val φ 0 = 1) : ¬ Module.Finite k Y := by
  intro finite
  let b := Module.finBasis k Y
  have near : ∀ᶠ x in 𝓝[≠] (0 : X), ∀ i, M.val (b i) x = M.val (b i) 0 :=
    eventually_all.mpr fun i => ((M.lc (b i)).eventually_eq 0).filter_mono nhdsWithin_le_nhds
  have punct : ∀ᶠ x in 𝓝[≠] (0 : X), x ≠ 0 := self_mem_nhdsWithin
  obtain ⟨x,nx,hx⟩ := (punct.and near).exists
  have equal : (LinearMap.proj x).comp M.val = (LinearMap.proj 0).comp M.val := b.ext hx
  have const (y : Y) : M.val y x = M.val y 0 := LinearMap.congr_fun equal y
  obtain ⟨g,hg⟩ := M.separates one nx ((const φ).trans one)
  exact hg (const _)

variable [CharP k 2]

theorem core_in (W : Submodule k Y) (nz : W ≠ ⊥) (stable : Stable ω W) :
    M.difference.range ≤ W := by
  intro y hy
  have mem : M.val y ∈ M.difference.range.map M.val := ⟨_,hy,rfl⟩
  rw [M.image] at mem
  obtain ⟨z,hz,e⟩ := M.contains W nz stable mem
  exact M.inj e ▸ hz

theorem diff_ball [Group.IsPerfect G] (even : ω M.J φ = φ) (one : M.val φ 0 = 1)
    (g : G) : ω g φ - φ ∈ M.difference.range := by
  rw [M.in_range]
  exact ⟨by rw [map_sub,← M.central_action,even],
    by rw [map_sub,Pi.sub_apply,M.eval_zero φ even one g φ even,sub_self]⟩

end
end ACSP.Weil.Model
