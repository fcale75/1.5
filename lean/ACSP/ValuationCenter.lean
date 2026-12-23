import ACSP.ValuationGerm

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {p : X ⟶ Spec (CommRingCat.of k)}

def fieldMap (p : X ⟶ Spec (CommRingCat.of k)) :
    CommRingCat.of k ⟶ X.functionField :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial

theorem fieldMap_spec :
    Spec.map (fieldMap p) = X.fromSpecStalk (genericPoint X) ≫ p := by
  unfold fieldMap
  rw [Spec.map_comp,Spec.map_comp,
    ← Scheme.fromSpecStalk_toSpecΓ,Category.assoc,Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc,toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

theorem lift [IsProper p] (V : ValuationSubring X.functionField)
    (base : ∀ c : k, (fieldMap p) c ∈ V) :
    ∃ l : Spec (CommRingCat.of V) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l =
        X.fromSpecStalk (genericPoint X) := by
  let r : CommRingCat.of k ⟶ CommRingCat.of V :=
    CommRingCat.ofHom ((fieldMap p).hom.codRestrict V base)
  let S : ValuativeCommSq p := {
    R := V
    K := X.functionField
    i₁ := X.fromSpecStalk (genericPoint X)
    i₂ := Spec.map r
    commSq := ⟨by
      rw [← Spec.map_comp]
      exact fieldMap_spec.symm⟩ }
  have h : UniversallyClosed p := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  have := h.1 S
  exact ⟨S.commSq.lift,S.commSq.fac_left⟩

theorem center [IsProper p] (V : ValuationSubring X.functionField)
    (base : ∀ c : k, (fieldMap p) c ∈ V) :
    ∃ x : X, ∃ a : X.presheaf.stalk x ⟶ CommRingCat.of V, IsLocalHom a.hom ∧
      ∀ (U : X.Opens) [Nonempty U] (hx : x ∈ U),
        X.presheaf.germ U x hx ≫ a ≫ CommRingCat.ofHom (algebraMap V X.functionField) =
          X.germToFunctionField U := by
  obtain ⟨l,e⟩ := lift V base
  exact center_of_lift V l e

end
end ACSP.Polarization.Finiteness
