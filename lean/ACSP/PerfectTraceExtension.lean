import ACSP.PELGroup
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # Trace coordinates over a commutative rational algebra -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable (S : Type) [CommRing S] [Algebra ℚ S]
variable {K : Type} [Field K] [NumberField K]

def traceOver (K : Type) [Field K] [NumberField K] : S ⊗[ℚ] K →ₗ[S] S :=
  ((Algebra.linearMap ℚ S).comp (Algebra.trace ℚ K)).liftBaseChange S

theorem traceOver_tmul (s : S) (x : K) :
    traceOver S K (s ⊗ₜ[ℚ] x) = Algebra.trace ℚ K x • s := by
  rw [traceOver,LinearMap.liftBaseChange_tmul,LinearMap.comp_apply,Algebra.linearMap_apply,
    smul_eq_mul,mul_comm,← Algebra.smul_def]

theorem traceOver_expand {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K) (x : S ⊗[ℚ] K) :
    x = ∑ i, traceOver S K (x * ((1:S) ⊗ₜ[ℚ] b i)) • ((1:S) ⊗ₜ[ℚ] b.traceDual i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [add_mul,map_add,add_smul,Finset.sum_add_distrib,← hx,← hy]
  | tmul s x =>
    have e := congrArg (fun y : K => s ⊗ₜ[ℚ] y) (b.traceDual.sum_repr x)
    simp only [TensorProduct.tmul_sum,Module.Basis.traceDual_repr_apply,
      Algebra.traceForm_apply, TensorProduct.tmul_smul,TensorProduct.smul_tmul'] at e
    simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,traceOver_tmul,
      TensorProduct.smul_tmul',smul_eq_mul]
    exact e.symm

theorem traceOver_separates (x : S ⊗[ℚ] K)
    (zero : ∀ y : K, traceOver S K (x * ((1:S) ⊗ₜ[ℚ] y)) = 0) : x = 0 := by
  rw [traceOver_expand S (Module.finBasis ℚ K) x]
  simp [zero]


end
end ACSP.Picard.Sim.Geometric
