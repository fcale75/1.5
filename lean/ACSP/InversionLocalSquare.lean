import ACSP.InversionTensorFrame
import ACSP.SheafSquareChart

/-! # The product of a local frame and its inverse translate -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M : X.Modules} {U : X.Opens}
    {α : L ⟶ (Scheme.Modules.pushforward s).obj L}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {inv : s ≫ s = 𝟙 X}

/-- On an invariant affine chart it suffices to identify the sections
of M with the tensor square of the sections of the line bundle L.
Neither a fixed basis nor the change of basis under s is specified. -/
structure LocalSquare (α : L ⟶ (Scheme.Modules.pushforward s).obj L)
    (η : M ⟶ (Scheme.Modules.pushforward s).obj M) (U : X.Opens) where
  affine : IsAffineOpen U
  stable : U ≤ s ⁻¹ᵁ U
  τ : Γ(L,U)
  basis : TensorFrame.Generator Γ(X,U) τ
  mul : Γ(L,U) ⊗[Γ(X,U)] Γ(L,U) ≃ₗ[Γ(X,U)] Γ(M,U)
  equivariant : ∀ x y, pullSection η stable (mul (x ⊗ₜ[Γ(X,U)] y)) =
    mul (pullSection α stable x ⊗ₜ[Γ(X,U)] pullSection α stable y)

variable (T : LocalSquare α η U)

theorem chart_involution (inv : s ≫ s = 𝟙 X) (aff : IsAffineOpen U) (h : U ≤ s ⁻¹ᵁ U) :
    Function.Involutive (s.appLE U U h).hom := by
  have eq : s.appLE U U h ≫ s.appLE U U h = 𝟙 _ := by
    apply Spec.map_injective
    apply (cancel_mono aff.fromSpec).mp
    rw [Spec.map_comp,Spec.map_id,Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec s aff aff,← Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec s aff aff,Category.assoc,
      inv,Category.comp_id,Category.id_comp]
  exact fun x => congrArg (fun f : Γ(X,U) ⟶ Γ(X,U) => f.hom x) eq

def normFrame : Γ(M,U) :=
  T.mul (T.τ ⊗ₜ[Γ(X,U)] pullSection α T.stable T.τ)

theorem normFrame_spec (over : s ≫ p = p) (lin : Linearized α inv) :
    TensorFrame.Generator Γ(X,U) (normFrame T) ∧
      pullSection η T.stable (normFrame T) = normFrame T :=
  TensorFrame.invariant T.basis _ (chart_involution inv T.affine T.stable)
    (pullSection α T.stable) (actOn_twice α over lin T.stable) (pull_smul α T.stable)
    (pullSection η T.stable) T.mul T.equivariant

theorem stable_iff (inv : s ≫ s = 𝟙 X) (T : LocalSquare α η U) (x : X) : s x ∈ U ↔ x ∈ U := by
  refine ⟨fun h => ?_,fun h => T.stable h⟩
  have k : s (s x) ∈ U := T.stable h
  rw [← Scheme.Hom.comp_apply,inv] at k
  exact k

end
end ACSP.Inversion.ProjectivePair.Cech
