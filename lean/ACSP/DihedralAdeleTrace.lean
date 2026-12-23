import ACSP.DihedralFunctionalSupport

/-! # The trace of an adele supported at a place of degree one

Expand in a rational basis. In the summand belonging to this place,
multiplication by a basis vector is multiplication by a scalar from
the completion of the rational field.
-/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing TensorProduct Classical
noncomputable section
open Picard.Sim.Away.Quadratic Picard.Sim.Away.Local
variable {F : Type} [Field F] [NumberField F]
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "b" => integralBasis F
local notation "j" => algebraMap F 𝔸ᶠ[F]
set_option maxHeartbeats 1200000

theorem expand_adele (x : A) :
    ∑ i, adelicScalar F (extendScalar ((b).coord i) x) * (j) ((b) i) = x := by
  let e := naturalAdelicBase (F := F)
  have h := congrArg e.equiv (tensorBasis_expand (e.equiv.symm x))
  rw [map_sum,RingEquiv.apply_symm_apply] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  rw [tensorBasis_component]
  let s := extendScalar ((b).coord i) x
  have left : adelicScalar F s = e.equiv (s ⊗ₜ[ℚ] (1:F)) :=
    FiniteAdeleRing.ext F fun v => (e.left s v).symm
  rw [left,← e.right,← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rfl

theorem trace_adele (x : A) :
    extendScalar (Algebra.trace ℚ F) x =
      ∑ i, extendScalar ((b).coord i) (x * (j) ((b) i)) := by
  have pure (s : S) (y : F) :
      extendScalar (Algebra.trace ℚ F) (adelicScalar F s * (j) y) =
        ∑ i, extendScalar ((b).coord i) (adelicScalar F s * (j) y * (j) ((b) i)) := by
    rw [extendScalar_linear,extendScalar_diagonal,Algebra.trace_eq_matrix_trace (b),
      Matrix.trace,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc,← map_mul,extendScalar_linear,extendScalar_diagonal]
    rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul]
    rfl
  conv_lhs => rw [← expand_adele x]
  rw [map_sum]
  simp_rw [pure]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_sum,← Finset.sum_mul,expand_adele]

end
end ACSP.Arithmetic.Dihedral
