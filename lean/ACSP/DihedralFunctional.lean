import ACSP.FiniteAdelicBaseChange

/-! # Extending rational linear functions of matrix entries to finite adeles -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing TensorProduct
noncomputable section

open Picard.Sim.Away.Quadratic
variable {F I J : Type} [Field F] [NumberField F]
set_option maxHeartbeats 900000

def extendScalar (l : F →ₗ[ℚ] ℚ) : 𝔸ᶠ[F] →+ 𝔸ᶠ[ℚ] :=
  (adelicFunctional l).toAddMonoidHom.comp naturalAdelicBase.equiv.symm.toAddMonoidHom

theorem extendScalar_continuous (l : F →ₗ[ℚ] ℚ) : Continuous (extendScalar l) := by
  have hc : Continuous (naturalAdelicBase (F := F)).equiv.symm := by
    rw [naturalAdelicBase_inducing.continuous_iff]
    simp only [Function.comp_def, RingEquiv.apply_symm_apply]
    exact continuous_id
  exact (continuous_tensor_iff _).mp hc l

theorem extendScalar_diagonal (l : F →ₗ[ℚ] ℚ) (x : F) :
    extendScalar l (algebraMap F 𝔸ᶠ[F] x) = algebraMap ℚ 𝔸ᶠ[ℚ] (l x) := by
  change adelicFunctional l (naturalAdelicBase.equiv.symm _) = _
  rw [← naturalAdelicBase.right x, RingEquiv.symm_apply_apply, adelicFunctional_tmul,
    Algebra.smul_def,mul_one]

variable [Fintype I] [DecidableEq I] (L : (I → F) →+ (J → ℚ))

def componentFunctional (i : I) (j : J) : F →ₗ[ℚ] ℚ :=
  (show F →+ ℚ from {
    toFun := fun x => L (Pi.single i x) j
    map_zero' := by simp
    map_add' := by intro x y; simp [Pi.single_add]
  }).toRatLinearMap

def extendEntries (z : I → 𝔸ᶠ[F]) (j : J) : 𝔸ᶠ[ℚ] :=
  ∑ i, extendScalar (componentFunctional L i j) (z i)

theorem extendEntries_continuous : Continuous (extendEntries L) :=
  continuous_pi fun _ => continuous_finsetSum _ fun i _ =>
    (extendScalar_continuous _).comp (continuous_apply i)

theorem extendEntries_diagonal (x : I → F) (j : J) :
    extendEntries L (fun i => algebraMap F 𝔸ᶠ[F] (x i)) j =
      algebraMap ℚ 𝔸ᶠ[ℚ] (L x j) := by
  unfold extendEntries
  simp only [extendScalar_diagonal,← map_sum]
  have h : ∑ i, Pi.single i (x i) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change algebraMap ℚ 𝔸ᶠ[ℚ] (∑ i, L (Pi.single i (x i)) j) = _
  rw [← Finset.sum_apply,← map_sum,h]

end
end ACSP.Arithmetic.Dihedral
