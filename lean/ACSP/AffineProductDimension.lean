import ACSP.AffineNormalization

/-! # Dimension of an affine product over a field

Normalize the first factor and base change the finite surjection along
the second. It suffices to compute the dimension of relative affine space.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Order
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k]
open CategoryTheory.Limits
local notation "S" => Spec (CommRingCat.of k)

variable {U V : Scheme.{0}} [IsAffine U] [Nonempty U] [IsAffine V]
    (f : U ⟶ Spec (CommRingCat.of k)) (g : V ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [LocallyOfFiniteType g]

theorem dim_product_affine :
    krullDim (pullback f g : Scheme) = krullDim U + krullDim V := by
  obtain ⟨n,j,fin,sur,eq,dim⟩ := normalization f
  let p := AffineSpace (Fin n) S ↘ S
  let e := pullbackRightPullbackFstIso p g j
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
  have eq' : j ≫ p = f := eq
  rw [← eq',← finite_dimension e.hom,finite_dimension (pullback.snd j (pullback.fst p g)),
    ← finite_dimension (AffineSpace.isPullback_map (n := Fin n) g).isoPullback.hom,
    dim_affine_space n V,dim,add_comm]

include f in
theorem dim_finite_affine : ∃ n : ℕ, krullDim U = n := by
  obtain ⟨n,_,_,_,_,dim⟩ := normalization f
  exact ⟨n,dim⟩

end
end ACSP.Inversion.ProjectivePair.Cech
