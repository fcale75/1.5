import ACSP.DeckAffineRings
import ACSP.CechCompositeIso

/-! # Descent along affine faithfully flat maps, including inseparable isogenies -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
set_option maxHeartbeats 2200000
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {p q : Z ⟶ Y} {g : Z ⟶ X}
  {M N : X.Modules} {U : X.Opens}

open TensorProduct

theorem flat_function {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {x : S} (eq : (1:S) ⊗ₜ[R] x = x ⊗ₜ[R] (1:S)) :
    ∃ y : R, algebraMap R S y = x := by
  have sq : (1:S) ⊗ₜ[R] (x ⊗ₜ[R] (1:R)) =
      (TensorProduct.mk R S R 1).lTensor S (x ⊗ₜ[R] (1:R)) := by
    apply (TensorProduct.assoc R S S R).symm.injective
    simp only [LinearMap.lTensor_tmul,TensorProduct.mk_apply,TensorProduct.assoc_symm_tmul,eq]
  obtain ⟨y,hy⟩ := section_equalizer _ sq
  have z := congrArg (TensorProduct.rid R S) hy
  rw [TensorProduct.rid_tmul,TensorProduct.rid_tmul,one_smul,Algebra.smul_def,mul_one] at z
  exact ⟨y,z⟩

theorem flat_coefficient (h : IsPullback p q f f) [IsAffineHom f] [Flat f] [Surjective f]
    (aff : IsAffineOpen U) (x : Γ(Y,f ⁻¹ᵁ U))
    (e : p.appLE (f ⁻¹ᵁ U) (p ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ q ⁻¹ᵁ (f ⁻¹ᵁ U)) inf_le_left x =
         q.appLE (f ⁻¹ᵁ U) (p ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ q ⁻¹ᵁ (f ⁻¹ᵁ U)) inf_le_right x) :
    ∃ y : Γ(X,U), f.app U y = x := by
  let _ := (f.app U).hom.toAlgebra
  have : Module.FaithfullyFlat Γ(X,U) Γ(Y,f ⁻¹ᵁ U) := faithful_on_preimage f aff
  obtain ⟨l,inj,eq⟩ := tensor_square (affine_square h aff)
  apply flat_function (R := Γ(X,U)) (S := Γ(Y,f ⁻¹ᵁ U))
  apply inj
  rw [eq,eq,map_one,map_one,one_mul,mul_one,e]

theorem flat_frame_injective (f : Y ⟶ X) [IsAffineHom f] [Flat f] [Surjective f]
    (aff : IsAffineOpen U) {e : Γ(M,U)} (he : FrameOn M U e) :
    Function.Injective ((pull f M).app U) := by
  let _ := (f.app U).hom.toAlgebra
  have : Module.FaithfullyFlat Γ(X,U) Γ(Y,f ⁻¹ᵁ U) := faithful_on_preimage f aff
  have gen : TensorFrame.Generator Γ(X,U) e := by
    have b := he U le_rfl
    unfold res at b
    change TensorFrame.Generator Γ(X,U) (M.presheaf.map (𝟙 (.op U)) e) at b
    rw [M.presheaf.map_id] at b
    exact b
  intro x y eq
  obtain ⟨a,rfl⟩ := gen.2 x
  obtain ⟨b,rfl⟩ := gen.2 y
  change pullSection f M U (a • e) = pullSection f M U (b • e) at eq
  rw [pull_smul,pull_smul] at eq
  have ab := (pull_generator f he).1 eq
  exact congrArg (fun c : Γ(X,U) => c • e)
    (FaithfulSMul.algebraMap_injective Γ(X,U) Γ(Y,f ⁻¹ᵁ U) ab)


end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
