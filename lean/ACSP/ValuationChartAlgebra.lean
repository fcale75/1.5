import ACSP.ValuationIntegrality

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {p : X ⟶ Spec (CommRingCat.of k)}

omit [AlgebraicGeometry.IsIntegral X] in
theorem scalars_finite [LocallyOfFiniteType p] {U : X.Opens} (aff : IsAffineOpen U) :
    (scalars p U).FiniteType := by
  have h := p.finiteType_appLE (isAffineOpen_top _ ) aff (by simp)
  exact h.comp (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)

variable [Algebra k X.functionField]
    (hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c)

include hk in
theorem generic_scalars (U : X.Opens) [Nonempty U] (c : k) :
    X.germToFunctionField U (scalars p U c) = algebraMap k X.functionField c := by
  rw [hk]
  unfold scalars fieldMap Scheme.germToFunctionField
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [← ConcreteCategory.comp_apply,X.presheaf.germ_res]

include hk in
theorem chart_fg [LocallyOfFiniteType p] {U : X.Opens} [Nonempty U] (aff : IsAffineOpen U) :
    ∃ B : Subalgebra k X.functionField, B.FG ∧
      ∀ x : X.functionField, x ∈ B ↔ ∃ a : Γ(X,U), X.germToFunctionField U a = x := by
  let := (scalars p U).toAlgebra
  let g : Γ(X,U) →ₐ[k] X.functionField := {
    toRingHom := (X.germToFunctionField U).hom
    commutes' := generic_scalars hk U }
  have ft : Algebra.FiniteType k Γ(X,U) := scalars_finite (p := p) aff
  exact ⟨(⊤ : Subalgebra k Γ(X,U)).map g,ft.out.map g,fun x =>
    ⟨fun ⟨y,_,e⟩ => ⟨y,e⟩,fun ⟨y,e⟩ => ⟨y,trivial,e⟩⟩⟩

end
end ACSP.Polarization.Finiteness
