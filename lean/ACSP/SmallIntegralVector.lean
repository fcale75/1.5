import ACSP.SmallVector
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Restrict scalars in the integral basis of a number field -/
namespace ACSP.Arithmetic.SmallVector
open Module NumberField Matrix
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem small (s : SpecialLinearGroup (Fin 4) F) :
    ∃ u : Fin 4 → 𝓞 F, s.val *ᵥ (algebraMap (𝓞 F) F ∘ u) ≠ 0 ∧
      ∀ i j, |(integralBasis F).repr ((s.val *ᵥ (algebraMap (𝓞 F) F ∘ u)) i) j| < 2 := by
  classical
  let b := Pi.basis fun _ : Fin 4 => integralBasis F
  let c := Pi.basis fun _ : Fin 4 => RingOfIntegers.basis F
  let f := (Matrix.toLin' s.val).restrictScalars ℚ
  have h : (LinearMap.toMatrix b b f).det = 1 := by
    rw [LinearMap.det_toMatrix,LinearMap.det_restrictScalars,LinearMap.det_toLin',s.property,
      map_one]
  have : Nonempty (Σ _ : Fin 4, Free.ChooseBasisIndex ℤ (𝓞 F)) :=
    ⟨⟨0,Classical.arbitrary _⟩⟩
  obtain ⟨z,nz,hz⟩ := rational _ h
  let u := c.equivFun.symm z
  let v := algebraMap (𝓞 F) F ∘ u
  have e : (fun j => (z j : ℚ)) = ⇑(b.repr v) := by
    funext j
    have eq : c.repr u j = z j := congrFun (c.equivFun.apply_symm_apply z) j
    rw [← eq]
    exact (integralBasis_repr_apply F (u j.1) j.2).symm
  rw [e,LinearMap.toMatrix_mulVec_repr] at hz
  refine ⟨u,?_,fun i j => hz ⟨i,j⟩⟩
  intro zero
  have n : v = 0 := by
    apply (Matrix.toLin' s.val).equivOfDetNeZero
      (by rw [LinearMap.det_toLin',s.property]; exact one_ne_zero) |>.injective
    rw [map_zero]
    exact zero
  apply nz
  funext j
  have hj := congrFun e j
  rw [n,map_zero,Finsupp.zero_apply] at hj
  exact Int.cast_eq_zero.mp hj

def bound (φ : F →+* ℂ) : ℝ := ∑ j, 2 * ‖φ (integralBasis F j)‖

theorem embedding (φ : F →+* ℂ) (x : F) (h : ∀ j, |(integralBasis F).repr x j| < 2) :
    ‖φ x‖ ≤ bound φ := by
  conv_lhs => rw [← (integralBasis F).sum_repr x,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Algebra.smul_def,map_mul,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [eq_ratCast,map_ratCast,Complex.norm_ratCast]
  exact_mod_cast (h i).le

end
end ACSP.Arithmetic.SmallVector
