import ACSP.AffineOrbitAction
import ACSP.OrbitEtaleAlgebra

/-! # The affine orbit projection to the spectrum of invariants -/
namespace ACSP.FreeAction
open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair.Cech
noncomputable section
variable {k G : Type} [Field k] [Group G]
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
variable {Y : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 1600000

namespace FreeRightAction
variable (D : FreeRightAction G Y)
local notation "B" => functions Y
local notation "A" => (fixed D.onRing : Type)

def projection : Y.left ⟶ Spec (CommRingCat.of A) :=
  Y.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))

theorem invariant (g : G) : (D.d g).left ≫ D.projection = D.projection := by
  unfold projection
  rw [← Category.assoc,Scheme.toSpecΓ_naturality,Category.assoc,← Spec.map_comp]
  congr 1
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => a.property g))

variable [IsAffine Y.left]

def scalars (Y : Over S) [IsAffine Y.left] : k →+* functions Y := (Spec.preimage (Y.left.isoSpec.inv ≫ Y.hom)).hom

theorem over_scalars :
    Y.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (scalars Y)) = Y.hom := by
  change Y.left.isoSpec.hom ≫ Spec.map (Spec.preimage (Y.left.isoSpec.inv ≫ Y.hom)) = _
  rw [Spec.map_preimage,Iso.hom_inv_id_assoc]

theorem fixed_scalar (c : k) : scalars Y c ∈ fixed D.onRing := by
  let u := CommRingCat.ofHom (scalars Y)
  intro g
  have e : u ≫ (D.d g).left.appTop = u := by
    apply Spec.map_injective
    apply (cancel_epi Y.left.toSpecΓ).mp
    rw [Spec.map_comp,← Category.assoc,← Scheme.toSpecΓ_naturality,Category.assoc,
      show Y.left.toSpecΓ ≫ Spec.map u = Y.hom from over_scalars,Over.w]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) c

def base : Spec (CommRingCat.of A) ⟶ S :=
  Spec.map (CommRingCat.ofHom ((scalars Y).codRestrict (fixed D.onRing) D.fixed_scalar))

def quotient : Over S := Over.mk D.base

def quotientMap : Y ⟶ D.quotient :=
  Over.homMk D.projection (by
    change D.projection ≫ D.base = Y.hom
    rw [projection,base,Category.assoc,← Spec.map_comp]
    exact over_scalars)

theorem quotient_cover [Finite G] :
    IsFinite D.quotientMap.left ∧ Etale D.quotientMap.left ∧ Surjective D.quotientMap.left := by
  obtain ⟨fin,faithful,et⟩ := finite_etale D.onRing D.ring_free
  let i := CommRingCat.ofHom (algebraMap A B)
  have : IsFinite (Spec.map i) := (IsFinite.SpecMap_iff i).mpr fin
  have : Etale (Spec.map i) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr et)
  have := ((flat_and_surjective_SpecMap_iff i).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr faithful)).2
  change IsFinite (Y.left.toSpecΓ ≫ Spec.map i) ∧ Etale (Y.left.toSpecΓ ≫ Spec.map i) ∧
    Surjective (Y.left.toSpecΓ ≫ Spec.map i)
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end FreeRightAction
end
end ACSP.FreeAction
