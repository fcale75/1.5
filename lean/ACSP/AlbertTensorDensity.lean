import ACSP.AlbertTensor

/-! # Density and continuity on the scalar extension -/
namespace ACSP.Cayley.Composition.Tensor
open Module TensorProduct Double
open scoped TensorProduct
noncomputable section
variable {F V : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V)
    (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
local notation "W" => K ⊗[F] V

attribute [local instance] entries normed
variable (dense : DenseRange (algebraMap F K))
local notation "ι" => inclusion (F := F) (V := V) K


include dense in
omit [CharZero F] [StarRing V] in
theorem image_dense : DenseRange ι := by
  let b := finBasis F V
  let c := b.baseChange K
  let f := Pi.map (fun _ : Fin (finrank F V) => algebraMap F K)
  have df : DenseRange f := DenseRange.piMap fun _ => dense
  have rng := c.equivFun.symm.surjective.denseRange.comp df
    c.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  apply (show Dense (Set.range (c.equivFun.symm ∘ f)) from rng).mono
  rintro _ ⟨x,rfl⟩
  refine ⟨b.equivFun.symm x,?_⟩
  rw [Function.comp_apply,Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smulₛₗ]
  unfold c
  rw [Basis.baseChange_apply]
  rfl

omit [CharZero F] [StarRing V] in
theorem multiplication : ContinuousMul W := by
  let m : (K ⊗[F] V) →ₗ[K] (K ⊗[F] V) →ₗ[K] (K ⊗[F] V) :=
    LinearMap.mk₂ K (fun x y => x * y) add_mul smul_mul_assoc mul_add
      (by intro a x b; rw [mul_smul_comm])
  exact ⟨((continuousBilinear m).continuous.comp continuous_fst).clm_apply continuous_snd⟩

omit [CharZero F] in
theorem involution_ct : Continuous (involution M K) :=
  (involution M K).continuous_of_finiteDimensional

omit [CharZero F] [Nontrivial V] [CompleteSpace K] [FiniteDimensional F V]
    [IsScalarTower F V V] [SMulCommClass F V V] in
theorem involution_incl (x : V) : involution M K (ι x) = ι (star x) :=
  involution_tmul M K 1 x

end
end ACSP.Cayley.Composition.Tensor
