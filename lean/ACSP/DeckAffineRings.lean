import ACSP.DeckComposition
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Faithful flatness and the coordinate ring of a fiber square -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
open Scheme.Modules
noncomputable section
variable {X Y : Scheme.{0}} {f : Y ⟶ X} {t u : Y ⟶ Y} {M : X.Modules}

open TensorProduct

theorem faithful_on_preimage (f : Y ⟶ X) [IsAffineHom f] [Flat f] [Surjective f]
    {U : X.Opens} (a : IsAffineOpen U) : (f.app U).hom.FaithfullyFlat := by
  have b := a.preimage f
  rw [f.app_eq_appLE,RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨f.flat_appLE a b _,?_⟩
  change Function.Surjective (Spec.map (f.appLE U _ le_rfl))
  intro x
  have hx : a.fromSpec x ∈ U := by
    change a.fromSpec x ∈ (U : Set X)
    rw [← a.range_fromSpec]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := f.surjective (a.fromSpec x)
  have mem : y ∈ Set.range b.fromSpec := by
    rw [b.range_fromSpec]
    change f y ∈ U
    rwa [hy]
  obtain ⟨z,rfl⟩ := mem
  refine ⟨z,a.fromSpec.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply,IsAffineOpen.SpecMap_appLE_fromSpec f a b le_rfl]
  exact hy

theorem tensor_square {R S P : CommRingCat.{0}} {i : R ⟶ S} {l r : S ⟶ P}
    (sq : IsPushout i i l r) :
    let _ := i.hom.toAlgebra
    ∃ e : S ⊗[R] S → P, Function.Injective e ∧ ∀ x y, e (x ⊗ₜ[R] y) = l x * r y := by
  let _ := i.hom.toAlgebra
  let h := CommRingCat.isPushout_tensorProduct R S S
  let e := h.isoIsPushout _ _ sq
  refine ⟨e.hom,e.commRingCatIsoToRingEquiv.injective,fun x y => ?_⟩
  have left : e.hom (x ⊗ₜ[R] (1:S)) = l x :=
    congrArg (fun m : S ⟶ P => m x) (h.inl_isoIsPushout_hom _ _ sq)
  have right : e.hom ((1:S) ⊗ₜ[R] y) = r y :=
    congrArg (fun m : S ⟶ P => m y) (h.inr_isoIsPushout_hom _ _ sq)
  rw [← left,← right,← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem affine_square {Z : Scheme.{0}} {p q : Z ⟶ Y} (sq : IsPullback p q f f)
    [IsAffineHom f] {U : X.Opens} (a : IsAffineOpen U) :
    IsPushout (f.app U) (f.app U)
      (p.appLE (f ⁻¹ᵁ U) (p ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ q ⁻¹ᵁ (f ⁻¹ᵁ U)) inf_le_left)
      (q.appLE (f ⁻¹ᵁ U) (p ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ q ⁻¹ᵁ (f ⁻¹ᵁ U)) inf_le_right) := by
  rw [f.app_eq_appLE]
  exact (isIso_pushoutSection_iff sq le_rfl le_rfl rfl).mp
    (isIso_pushoutSection_of_isAffineOpen sq le_rfl le_rfl rfl a (a.preimage f) (a.preimage f))

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
