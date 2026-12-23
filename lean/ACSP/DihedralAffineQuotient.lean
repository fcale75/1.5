import ACSP.DihedralDivisorKernel
import ACSP.AffineFrameIso

/-! # Detecting divisibility on an affine open by the ring modulo one equation -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap FirstPull
noncomputable section
set_option maxHeartbeats 1800000
variable {X Y Z W : Scheme.{0}} {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {U : X.Opens} {j : Y ⟶ X} {f : Z ⟶ X} {g : W ⟶ Z}
namespace SectionDivisor

theorem fromSpec_top (h : IsAffineOpen U) :
    h.fromSpec.appLE U ⊤ h.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso Γ(X,U)).inv := by
  rw [Scheme.Hom.appLE,h.fromSpec_app_self,Category.assoc,← Functor.map_comp]
  simp

theorem test_app (h : IsAffineOpen U) {R : CommRingCat.{0}} (φ : Γ(X,U) ⟶ R) :
    ∃ t : Spec R ⟶ X, t ⁻¹ᵁ U = ⊤ ∧ ∀ b : Γ(X,U), t.app U b = 0 ↔ φ b = 0 := by
  let t := Spec.map φ ≫ h.fromSpec
  have u : t ⁻¹ᵁ U = ⊤ := by
    change Spec.map φ ⁻¹ᵁ (h.fromSpec ⁻¹ᵁ U) = ⊤
    rw [h.fromSpec_preimage_self]
    rfl
  have e : t.appLE U ⊤ u.ge = φ ≫ (Scheme.ΓSpecIso R).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality,← fromSpec_top h]
    have ec := Scheme.Hom.appLE_comp_appLE (Spec.map φ) h.fromSpec U ⊤ ⊤
      h.fromSpec_preimage_self.ge (by exact le_rfl)
    have et : (Spec.map φ).appTop =
        (Spec.map φ).appLE ⊤ ⊤ (by exact le_rfl) := (Spec.map φ).app_eq_appLE (U := ⊤)
    rw [et]
    exact ec.symm
  refine ⟨t,u,fun b => ?_⟩
  have ie : IsIso (homOfLE u.ge) := show IsIso (eqToHom u.symm) from inferInstance
  have h₁ := ConcreteCategory.bijective_of_isIso
    ((Spec R).presheaf.map (homOfLE u.ge).op)
  have h₂ := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv
  rw [← h₁.injective.eq_iff,map_zero,← h₂.injective.eq_iff,map_zero]
  exact iff_of_eq (congrArg (fun a : Γ(X,U) ⟶ Γ(Spec R,⊤) => a b = 0) e)

theorem test_divisor (h : IsAffineOpen U) (a : Γ(X,U)) :
    ∃ (Z : Scheme.{0}) (t : Z ⟶ X), t ⁻¹ᵁ U = ⊤ ∧
      ∀ b : Γ(X,U), t.app U b = 0 ↔ a ∣ b := by
  let I : Ideal Γ(X,U) := Ideal.span {a}
  obtain ⟨t,u,e⟩ := test_app h (CommRingCat.ofHom (Ideal.Quotient.mk I))
  exact ⟨_,t,u,fun b => (e b).trans (Ideal.Quotient.eq_zero_iff_mem.trans
    Ideal.mem_span_singleton)⟩

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
