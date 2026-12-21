import ACSP.ExternalTensorMap

/-! # Linearity of multiplication on the open where the second bundle is trivial -/
namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory LocalFrameMap Scheme.Modules
noncomputable section
variable {X Y Z : Scheme.{0}} {L : X.Modules} {N : Y.Modules} {M : Z.Modules}
    {f : X ⟶ Z} {π : X ⟶ Y}
    (T : TensorPairing ((pullback f).obj M) ((pullback π).obj N) L)
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] {p : Y ⟶ Spec (CommRingCat.of k)}
    {q : X ⟶ Spec (CommRingCat.of k)} {r : Z ⟶ Spec (CommRingCat.of k)}
    (hp : π ≫ p = q) (hf : f ≫ r = q)

def imageSections (hp : π ≫ p = q) (L : X.Modules) (U : Y.Opens) :
    Sections q L (π ⁻¹ᵁ U) ≃ₗ[k] Sections p ((pushforward π).obj L) U where
  toFun w := w
  invFun w := w
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c w := by
    have h := BundleChain.scalar_over hp (𝟙 ((pushforward π).obj L)) c
    rw [Category.comp_id,Category.id_comp] at h
    exact congrArg (fun a => (Scheme.Modules.Hom.app a U) w) h.symm

def sectionPull (hf : f ≫ r = q) (M : Z.Modules) (V : X.Opens) :
    Sections r M ⊤ →ₗ[k] Sections q ((pullback f).obj M) V :=
  (restrict q _ (show V ≤ f ⁻¹ᵁ ⊤ from fun _ _ => trivial)).comp
    ((imageSections hf _ ⊤).symm.toLinearMap.comp
      (onSections r ((pullbackPushforwardAdjunction f).unit.app M) ⊤))

def localSections (hp : π ≫ p = q) (hf : f ≫ r = q) (U : Y.Opens) (x : Γ(N,U)) :
    Sections r M ⊤ →ₗ[k] Sections p ((pushforward π).obj L) U :=
  let g := (T.mul (π ⁻¹ᵁ U)).flip (LocalFrameMap.pullSection π N U x)
  let h : Sections q ((pullback f).obj M) (π ⁻¹ᵁ U) →ₗ[k] Sections q L (π ⁻¹ᵁ U) :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun c w => map_smul g (scalars q _ c) w }
  (imageSections hp L U).toLinearMap.comp (h.comp (sectionPull hf M _))

theorem localSections_apply (U : Y.Opens) (x : Γ(N,U)) (s : Sections r M ⊤) :
    T.localSections hp hf U x s = (T.multiply s).app U x :=
  (T.multiply_app s U x).symm

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
