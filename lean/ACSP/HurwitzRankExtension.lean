import ACSP.HurwitzFiniteRanks
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Matrix ranks after extending the field

Factor the linear map through its image. Extension of scalars
preserves both the surjection onto that image and its inclusion.
-/
namespace ACSP.Hurwitz.Extension
open Words Presentation Module groupCohomology
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {V : Rep.{0} k H} {W : Rep.{0} K H} {n : ℕ}
    (b : Basis (Fin n) k V) (c : Basis (Fin n) K W)

theorem image_extension (K : Type) [Field K] [Algebra k K]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (f : M →ₗ[k] N) :
    finrank K (f.baseChange K).range = finrank k f.range := by
  have eq : f.baseChange K = (f.range.subtype.baseChange K).comp (f.rangeRestrict.baseChange K) := by
    rw [← LinearMap.baseChange_comp,LinearMap.subtype_comp_rangeRestrict]
  have sur := LinearMap.baseChange_surjective K
    (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict f))
  rw [eq,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr sur)]
  exact (Submodule.toBaseChange.toLinearEquiv K f.range).finrank_eq.symm.trans
    Module.finrank_baseChange

theorem rank_extension (K : Type) [Field K] [Algebra k K]
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J k) : (M.map (algebraMap k K)).rank = M.rank := by
  let u := Pi.basisFun k J
  let v := Pi.basisFun k I
  let f := Matrix.toLin u v M
  have e : LinearMap.toMatrix u v f = M := LinearMap.toMatrix_toLin _ _ _
  have h := LinearMap.toMatrix_baseChange K f u v
  rw [e] at h
  rw [← h,Matrix.rank_eq_finrank_range_toLin _ (Algebra.TensorProduct.basis K v)
    (Algebra.TensorProduct.basis K u),Matrix.toLin_toMatrix,image_extension]
  exact (Matrix.rank_eq_finrank_range_toLin M v u).symm

end
end ACSP.Hurwitz.Extension
