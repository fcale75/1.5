import ACSP.LocalSurvival

/-! # Restriction to a direct factor

The translates by the complementary factor carry one local copy to
other copies. Their sum is stable under the whole group.
-/
namespace ACSP.ClassSet
open Weil Detection Picard
noncomputable section
variable {A G K X Y : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* Y ≃ₗ[K] Y)

def copies : Submodule K X :=
  Submodule.span K {x : X | ∃ l : Y →ₗ[K] X, Function.Injective l ∧
    (∀ g y, l (τ g y) = π (v.incl g) (l y)) ∧ ∃ y, l y = x}

theorem copies_stable : Stable π (copies v π τ) := by
  intro a
  change copies v π τ ≤ (copies v π τ).comap (π a).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨l,inj,eq,y,rfl⟩
  let d := v.proj a
  let b := a * (v.incl d)⁻¹
  have hb : v.proj b = 1 := by unfold b d; rw [map_mul,map_inv,v.left,mul_inv_cancel]
  change π a (l y) ∈ copies v π τ
  apply Submodule.subset_span
  refine ⟨(π b).toLinearMap.comp l,(π b).injective.comp inj,?_,τ d y,?_⟩
  · intro g z
    change π b (l (τ g z)) = π (v.incl g) (π b (l z))
    rw [eq,← LinearEquiv.mul_apply,← map_mul,← (v.apart g b hb).eq,map_mul,LinearEquiv.mul_apply]
  change π b (l (τ d y)) = π a (l y)
  rw [eq,← LinearEquiv.mul_apply,← map_mul,show b * v.incl d = a from inv_mul_cancel_right _ _]

variable {v π τ}
theorem local_isotypic (irr : ∀ U, Stable π U → U ≠ ⊥ → U = ⊤)
    (l : Y →ₗ[K] X) (inj : Function.Injective l)
    (eq : ∀ g y, l (τ g y) = π (v.incl g) (l y))
    (y : Y) (ny : l y ≠ 0) : copies v π τ = ⊤ := by
  apply irr _ (copies_stable v π τ)
  exact (Submodule.ne_bot_iff _).mpr ⟨_,Submodule.subset_span ⟨l,inj,eq,y,rfl⟩,ny⟩

theorem local_smooth [TopologicalSpace A] [TopologicalSpace G]
    (ct : Continuous v.incl) (sm : Smooth π)
    (l : Y →ₗ[K] X) (inj : Function.Injective l)
    (eq : ∀ g y, l (τ g y) = π (v.incl g) (l y)) : Smooth τ := by
  intro y
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    ((sm (l y)).comp_continuous ct) g] with u hu
  apply inj
  rw [eq,eq]
  exact hu

end
end ACSP.ClassSet
