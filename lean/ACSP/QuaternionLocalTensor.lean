import ACSP.QuaternionConjugation
import Mathlib.LinearAlgebra.TensorProduct.Free

/-! # Quaternion coordinates for the scalar extension at every place -/
namespace ACSP.Hermitian.QuaternionModel
open Module QuaternionAlgebra
open scoped Quaternion TensorProduct
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (K : Type) [Field K] [Algebra F K]
local notation "σ" => algebraMap F K
local notation "A" => B.Local (algebraMap F K)

theorem tensor_coordinates :
    ∃ e : K ⊗[F] D ≃ₐ[K] (A), ∀ (x : K) (z : D), e (x ⊗ₜ[F] z) = x • B.toLocal σ z := by
  let f : D →ₐ[F] (A) := { toRingHom := B.toLocal σ, commutes' := B.local_scalar σ }
  let g := AlgHom.liftEquiv F K D (A) f
  have tm (x : K) (z : D) : g (x ⊗ₜ[F] z) = x • B.toLocal σ z :=
    AlgHom.liftEquiv_tmul f x z
  have surj : Function.Surjective g := by
    intro y
    obtain ⟨v,rfl⟩ := (B.localModel σ).vector.surjective y
    refine ⟨∑ i, v i ⊗ₜ[F] B.vector (Pi.single i 1),?_⟩
    rw [map_sum]
    have axis (i : Fin 4) :
        B.toLocal σ (B.vector (Pi.single i 1)) = (B.localModel σ).vector (Pi.single i 1) := by
      rw [B.local_vector]
      congr 1
      funext j
      simp [Pi.single_apply,apply_ite]
    simp only [tm,axis,← map_smul,← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have dim : finrank K (K ⊗[F] D) = finrank K (A) := by
    rw [finrank_baseChange,B.equiv.toLinearEquiv.finrank_eq,finrank_eq_four,finrank_eq_four]
  have fd : FiniteDimensional F D := B.equiv.toLinearEquiv.symm.finiteDimensional
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := g.toLinearMap) dim).mpr surj
  exact ⟨AlgEquiv.ofBijective g ⟨inj,surj⟩,tm⟩

theorem division_tensor :
    NoZeroDivisors (K ⊗[F] D) ↔ NoZeroDivisors (A) := by
  obtain ⟨e,_⟩ := B.tensor_coordinates K
  constructor
  · intro h
    exact e.symm.injective.noZeroDivisors _ (map_zero _) (map_mul _)
  · intro h
    exact e.injective.noZeroDivisors _ (map_zero _) (map_mul _)

end
end ACSP.Hermitian.QuaternionModel
