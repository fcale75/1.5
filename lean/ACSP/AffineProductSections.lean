import ACSP.ProductSectionBasis

/-! # Coordinates of functions on an affine chart of the product -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X Y : Scheme.{0}} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {L M N : X.Modules} {P : Y.Modules}
    {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

namespace FirstSpace
open ACSP.TwoLines.FiniteKernel
variable {C D : FirstSpace k} (Q : Coefficients D A) (π : Map C D)
    (b : Basis I k A)

theorem Coefficients.affine_basis
    (sq : IsPullback π.f Q.projection.left C.p (base k A).hom)
    {U : C.X.Opens} (aff : IsAffineOpen U) :
    Function.Bijective (fun c : I → Γ(C.X,U) =>
      ∑ j, π.f.app U (c j) * Q.localMap (π.f ⁻¹ᵁ U) (b j)) := by
  have : IsAffine (base k A).left := isAffine_Spec _
  have e : π.f ⁻¹ᵁ U = π.f ⁻¹ᵁ U ⊓ Q.projection.left ⁻¹ᵁ ⊤ := by simp
  have h := (isIso_pushoutSection_iff sq (US := ⊤) (UT := ⊤)
      (UX := U) le_rfl le_top e).mp
    (isIso_pushoutSection_of_isAffineOpen sq _ _ e (isAffineOpen_top _)
      (isAffineOpen_top _) aff)
  let i := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ C.p.appLE ⊤ U le_top
  let r := CommRingCat.ofHom (Q.localMap (π.f ⁻¹ᵁ U))
  apply pushout_basis b i (π.f.app U) r
  refine h.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso (CommRingCat.of A))
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [i]
  · change (Spec.map (CommRingCat.ofHom (algebraMap k A))).appLE ⊤ ⊤ le_rfl ≫ _ = _
    have nat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k A))
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at nat
    exact nat
  · rw [Iso.refl_hom,Iso.refl_hom,Category.comp_id,Category.id_comp,
      ← Scheme.Hom.app_eq_appLE]
  · rw [Iso.refl_hom,Category.comp_id]
    apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of A)).inv).mp
    change (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ Q.toAffine.appTop ≫
        D.X.presheaf.map (homOfLE le_top).op =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ r
    rw [Iso.inv_hom_id_assoc]
    rw [← Category.assoc,Q.on_functions]
    rfl

end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
