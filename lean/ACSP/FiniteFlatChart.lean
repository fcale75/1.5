import ACSP.FiniteFlatOpen

/-! # Generic flatness in the finite dominant case -/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
variable {X Y Z T : Scheme.{0}}

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [Surjective f] [IsLocallyNoetherian Y]

theorem affine_chart [IsAffine X] [IsAffine Y] :
    ∃ (U : Scheme) (_ : Nonempty U) (i : U ⟶ X), IsOpenImmersion i ∧ Flat (i ≫ f) := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have : IsNoetherianRing Γ(Y, ⊤) :=
    IsLocallyNoetherian.component_noetherian (X := Y) ⟨⊤,isAffineOpen_top Y⟩
  obtain ⟨U,ne,i,op,flat⟩ := open_flat_spec f.appTop f.finite_appTop (f.app_injective ⊤)
  refine ⟨U,ne,i ≫ X.isoSpec.inv,inferInstance,?_⟩
  have e : X.isoSpec.inv ≫ f = Spec.map f.appTop ≫ Y.isoSpec.inv := by
    rw [← cancel_epi X.isoSpec.hom,Iso.hom_inv_id_assoc,← Category.assoc]
    change f = (X.toSpecΓ ≫ Spec.map f.appTop) ≫ Y.isoSpec.inv
    rw [← Scheme.toSpecΓ_naturality,Category.assoc]
    exact (by change f = f ≫ Y.isoSpec.hom ≫ Y.isoSpec.inv; rw [Iso.hom_inv_id,Category.comp_id])
  rw [Category.assoc,e,← Category.assoc]
  infer_instance

theorem flat_chart :
    ∃ (U : Scheme) (_ : Nonempty U) (i : U ⟶ X), IsOpenImmersion i ∧ Flat (i ≫ f) := by
  obtain ⟨R,i,_,a,_⟩ := Y.exists_Spec_apply_eq (genericPoint Y)
  let j := pullback.fst f i
  let p := pullback.snd f i
  obtain ⟨b,_⟩ := p.surjective a
  have : Nonempty (Spec R) := ⟨a⟩
  have : Nonempty (pullback f i : Scheme) := ⟨b⟩
  have : AlgebraicGeometry.IsIntegral (Spec R) := isIntegral_of_isOpenImmersion i
  have : AlgebraicGeometry.IsIntegral (pullback f i) := isIntegral_of_isOpenImmersion j
  have : IsLocallyNoetherian (Spec R) := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨U,ne,l,op,flat⟩ := affine_chart p
  refine ⟨U,ne,l ≫ j,inferInstance,?_⟩
  rw [Category.assoc,show j ≫ f = p ≫ i from pullback.condition,← Category.assoc]
  infer_instance

end
end ACSP.FiniteDegree
