import ACSP.OddKernel
import ACSP.WeilBall

/-!
# From one detected vector to the full Weil module at any odd place

Use the local groups one at a time. A vector in the image of 1+J
detected on the odd tower forces the common spherical vector to
survive modulo invariant characters. At a second place, a nonzero
kernel would contain every difference of translates of this vector.
-/
namespace ACSP.OddTower
open Kernel Filter Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {E A k G Y : Type} [Group E] [Group A] [Field k] [TopologicalSpace E]
    [IsTopologicalGroup E] [Group G] [AddCommGroup Y] [Module k Y]
    {p : E →* A} {U : Subgroup A} {j : G →* A} {ω : G →* Y ≃ₗ[k] Y}
    {T : Y →ₗ[k] V (U.comap p) k}

structure Compatible (j : G →* A) (ω : G →* Y ≃ₗ[k] Y)
    (T : Y →ₗ[k] V (U.comap p) k) : Prop where
  commute : ∀ h ∈ j.range, ∀ u ∈ U, Commute h u
  equiv : ∀ a g, ∀ e : p g = j a, ∀ y x,
    (T (ω a y)).val x = (T y).val (move p commute g ⟨a,e.symm⟩ x)

namespace Compatible
variable (h : Compatible j ω T)

include h in
omit [IsTopologicalGroup E] in
theorem stable (onto : Function.Surjective p) : Weil.Stable ω T.ker := by
  intro a y hy
  obtain ⟨g,e⟩ := onto (j a)
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  funext x
  rw [h.equiv a g e,LinearMap.mem_ker.mp hy]
  rfl

include h in
theorem acts (onto : Function.Surjective p) (a : G) (y : Y) :
    project (k := k) p U (T (ω a y)) =
      adelic k onto (ker_inner p) (j a) (project (k := k) p U (T y)) := by
  obtain ⟨g,e⟩ := onto (j a)
  rw [← e,adelic_apply]
  change (invariants E p.ker k).mkQ _ = onX E p.ker k g ((invariants E p.ker k).mkQ _)
  rw [onX_apply]
  apply congrArg
  apply Subtype.ext
  funext x
  change (T (ω a y)).val (inc p U x) = (T y).val (inc p U (g⁻¹ • x))
  rw [h.equiv a g e]
  apply congrArg
  apply Subtype.ext
  change g⁻¹*x.val*g = g⁻¹*x.val*(g⁻¹)⁻¹
  rw [inv_inv]

variable {P X : Type} [Field P] [AddCommGroup X] [Module P X]
    [TopologicalSpace X] [NeBot (𝓝[≠] (0 : X))] [CharP k 2] [Group.IsPerfect G]
    (M : Weil.Model P X ω) {φ : Y}

include h in
theorem survives (onto : Function.Surjective p) (one : M.val φ 0 = 1)
    (b : Y) (hb : b ∈ M.difference.range) (detect : T b ≠ 0) :
    project (k := k) p U (T φ) ≠ 0 := by
  intro vanish
  have : Group.IsPerfect j.range := Group.IsPerfect.ofSurjective
    (f := j.rangeRestrict) j.rangeRestrict_surjective
  obtain ⟨a,ne⟩ := M.moves one
  obtain ⟨g,e⟩ := onto (j a)
  have same : T (ω a φ) = T φ := by
    apply Subtype.ext
    funext x
    exact (h.equiv a g e φ x).trans (fixed onto h.commute _ vanish g ⟨a,e.symm⟩ x)
  have nz : T.ker ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨ω a φ - φ,LinearMap.mem_ker.mpr (by rw [map_sub,same,sub_self]),sub_ne_zero.mpr ne⟩
  exact detect (LinearMap.mem_ker.mp (M.core_in _ nz (h.stable onto) hb))

include h in
theorem injective [j.range.Normal] (onto : Function.Surjective p)
    (criterion : Centrality p.ker p j.range)
    (one : M.val φ 0 = 1) (even : ω M.J φ = φ)
    (survival : project (k := k) p U (T φ) ≠ 0) :
    Function.Injective ((project p U).comp T) := by
  let F := (project p U).comp T
  have eq (a : G) (y : Y) : F (ω a y) = adelic k onto (ker_inner p) (j a) (F y) :=
    h.acts onto a y
  have stable : Weil.Stable ω F.ker := by
    intro a y hy
    rw [LinearMap.mem_ker,eq,LinearMap.mem_ker.mp hy,map_zero]
  have : Group.IsPerfect j.range := Group.IsPerfect.ofSurjective
    (f := j.rangeRestrict) j.rangeRestrict_surjective
  apply LinearMap.ker_eq_bot.mp
  by_contra nz
  have small := M.core_in _ nz stable
  apply survival
  apply no_local_fixed onto (ker_inner p) criterion (F φ)
  rintro ⟨_,a,rfl⟩
  have zero := LinearMap.mem_ker.mp (small (M.diff_ball even one a))
  rw [map_sub,eq,sub_eq_zero] at zero
  exact zero

end Compatible
end
end ACSP.OddTower
