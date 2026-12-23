import ACSP.CoherentEulerIso

/-! # The cohomology exact sequence as vector spaces in all degrees -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Inversion.ProjectivePair.Cech Module
noncomputable section
set_option maxHeartbeats 2400000
attribute [local instance] hasExtForEuler
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))
    {S : ShortComplex X.Modules} (e : S.ShortExact)

def connecting (n : ℕ) : sheafGroup p S.X₃ n →ₗ[k] sheafGroup p S.X₁ (n+1) where
  toFun x := (show higherExt S.X₃ n from x).comp (additive_exact e).extClass rfl
  map_add' x y := Ext.add_comp (show higherExt S.X₃ n from x)
    (show higherExt S.X₃ n from y) _ rfl
  map_smul' a x := by
    let u := scalarOnSequence p S a
    let h := additive_exact e
    change ((show higherExt S.X₃ n from x).comp (Ext.mk₀ u.τ₃) (add_zero n)).comp h.extClass rfl =
      ((show higherExt S.X₃ n from x).comp h.extClass rfl).comp (Ext.mk₀ u.τ₁) (add_zero _)
    rw [Ext.comp_assoc_of_second_deg_zero,Ext.comp_assoc_of_third_deg_zero,h.extClass_naturality h u]

include e in
theorem initial : Function.Injective (cohomologyMap p 0 S.f) := by
  have := (additive_exact e).mono_f
  exact Ext.postcomp_mk₀_injective_of_mono (wholeObject X).A (S.map (additiveSheaf X)).f

theorem exact_left (n : ℕ) :
    Function.Exact (connecting p e n) (cohomologyMap p (n+1) S.f) := by
  intro x
  refine ⟨fun h => Ext.covariant_sequence_exact₁ (wholeObject X).A (additive_exact e) x h rfl,?_⟩
  rintro ⟨u,rfl⟩
  let h := additive_exact e
  change ((show higherExt S.X₃ n from u).comp h.extClass rfl).comp
    (Ext.mk₀ (S.map (additiveSheaf X)).f) (add_zero _) = 0
  rw [Ext.comp_assoc_of_third_deg_zero,h.extClass_comp,Ext.comp_zero]

include e in
theorem exact_middle (n : ℕ) :
    Function.Exact (cohomologyMap p n S.f) (cohomologyMap p n S.g) := by
  intro x
  refine ⟨fun h => Ext.covariant_sequence_exact₂ (wholeObject X).A (additive_exact e) x h,?_⟩
  rintro ⟨u,rfl⟩
  change ((show higherExt S.X₁ n from u).comp (Ext.mk₀ ((additiveSheaf X).map S.f))
    (add_zero _)).comp (Ext.mk₀ ((additiveSheaf X).map S.g)) (add_zero _) = 0
  rw [Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,← Functor.map_comp,S.zero,
    Functor.map_zero,Ext.mk₀_zero,Ext.comp_zero]

theorem exact_right (n : ℕ) :
    Function.Exact (cohomologyMap p n S.g) (connecting p e n) := by
  intro x
  refine ⟨fun h => Ext.covariant_sequence_exact₃ (wholeObject X).A (additive_exact e) x rfl h,?_⟩
  rintro ⟨u,rfl⟩
  let h := additive_exact e
  change ((show higherExt S.X₂ n from u).comp (Ext.mk₀ (S.map (additiveSheaf X)).g)
    (add_zero _)).comp h.extClass rfl = 0
  rw [Ext.comp_assoc_of_second_deg_zero,h.comp_extClass,Ext.comp_zero]

end
end ACSP.Polarization.Snapper
