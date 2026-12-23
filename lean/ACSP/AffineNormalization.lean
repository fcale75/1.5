import ACSP.FiniteCoverDimension
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! # Dimension via finite maps to affine space -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Order
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k]
open CategoryTheory.Limits
local notation "S" => Spec (CommRingCat.of k)

theorem dim_affine_space (n : ℕ) (X : Scheme.{0}) [IsAffine X] [IsLocallyNoetherian X] :
    krullDim (AffineSpace (Fin n) X) = krullDim X + n := by
  rw [finite_dimension (AffineSpace.isoOfIsAffine (Fin n) X).hom,
    finite_dimension X.isoSpec.hom,krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum _),
    krullDim_orderDual,krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum _),krullDim_orderDual]
  change ringKrullDim (MvPolynomial (Fin n) Γ(X, ⊤)) = ringKrullDim Γ(X, ⊤) + n
  have : IsNoetherianRing Γ(X, ⊤) := IsLocallyNoetherian.component_noetherian
    (X := X) ⟨⊤,isAffineOpen_top X⟩
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,Nat.card_fin]

theorem dim_field (k : Type) [Field k] : krullDim (Spec (CommRingCat.of k)) = 0 := by
  rw [krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum _),krullDim_orderDual]
  exact Order.krullDim_eq_zero

theorem normalization {U : Scheme.{0}} [IsAffine U] [Nonempty U]
    (f : U ⟶ S) [LocallyOfFiniteType f] :
    ∃ (n : ℕ) (j : U ⟶ AffineSpace (Fin n) S), IsFinite j ∧ Surjective j ∧
      j ≫ (AffineSpace (Fin n) S ↘ S) = f ∧ krullDim U = n := by
  let u := Spec.preimage (U.isoSpec.inv ≫ f)
  have eu : Spec.map u = U.isoSpec.inv ≫ f := Spec.map_preimage _
  have : LocallyOfFiniteType (Spec.map u) := by rw [eu]; infer_instance
  let := u.hom.toAlgebra
  have : Nonempty (⊤ : U.Opens) := ⟨⟨Classical.arbitrary U,trivial⟩⟩
  have : Algebra.FiniteType k Γ(U, ⊤) :=
    RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff
      (P := @LocallyOfFiniteType) (φ := u)).mp ‹_›)
  obtain ⟨n,g,inj,fin⟩ := exists_finite_inj_algHom_of_fg k Γ(U, ⊤)
  let v := CommRingCat.ofHom g.toRingHom
  have : IsFinite (Spec.map v) := (IsFinite.SpecMap_iff v).mpr fin
  have : Surjective (Spec.map v) := ⟨fin.to_isIntegral.comap_surjective inj⟩
  let e := AffineSpace.SpecIso (Fin n) (CommRingCat.of k)
  let j := U.isoSpec.hom ≫ Spec.map v ≫ e.inv
  have : IsFinite j := by unfold j; infer_instance
  have : Surjective j := by unfold j; infer_instance
  refine ⟨n,j,‹_›,‹_›,?_,?_⟩
  · unfold j e
    rw [Category.assoc,Category.assoc,AffineSpace.SpecIso_inv_over,← Spec.map_comp]
    have h : CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := k)) ≫ v = u :=
      CommRingCat.hom_ext (RingHom.ext fun x => g.commutes x)
    rw [h,eu,Iso.hom_inv_id_assoc]
  · rw [finite_dimension j,dim_affine_space,dim_field,zero_add]

end
end ACSP.Inversion.ProjectivePair.Cech
