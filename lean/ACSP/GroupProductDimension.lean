import ACSP.AffineProductDimension
import ACSP.GroupChartDimension

/-! # Krull dimension of a product of algebraic groups -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Order
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k]
open CategoryTheory.Limits
local notation "S" => Spec (CommRingCat.of k)
open MonoidalCategory CartesianMonoidalCategory
variable [IsAlgClosed k] (X Y : Over (Spec (CommRingCat.of k))) [GrpObj X] [GrpObj Y]
  [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]

theorem group_dimension_nat : ∃ n : ℕ, krullDim X.left = n := by
  obtain ⟨U,hU,ne⟩ := affine_at_origin X
  have : IsAffine U.toScheme := hU
  have : Nonempty U.toScheme := ne
  rw [group_open_dimension (X := X) U.ι]
  exact dim_finite_affine (U.ι ≫ X.hom)

theorem group_dimension_product :
    krullDim (X ⊗ Y).left = krullDim X.left + krullDim Y.left := by
  obtain ⟨U,hU,neU⟩ := affine_at_origin X
  obtain ⟨V,hV,neV⟩ := affine_at_origin Y
  have : IsAffine U.toScheme := hU
  have : Nonempty U.toScheme := neU
  have : IsAffine V.toScheme := hV
  have : Nonempty V.toScheme := neV
  let f := U.ι ≫ X.hom
  let g := V.ι ≫ Y.hom
  let j := (pullbackRightPullbackFstIso X.hom g U.ι).inv ≫
    pullback.snd U.ι (pullback.fst X.hom g) ≫
    (pullbackLeftPullbackSndIso X.hom Y.hom V.ι).inv ≫
    pullback.fst (pullback.snd X.hom Y.hom) V.ι
  have : IsOpenImmersion j := by unfold j; infer_instance
  have : Nonempty (pullback f g : Scheme) := by infer_instance
  have : LocallyOfFiniteType (X ⊗ Y).hom := by rw [Over.tensorObj_hom]; infer_instance
  rw [group_open_dimension (X := X ⊗ Y) j,
    group_open_dimension (X := X) U.ι,group_open_dimension (X := Y) V.ι]
  exact dim_product_affine f g

end
end ACSP.Inversion.ProjectivePair.Cech
