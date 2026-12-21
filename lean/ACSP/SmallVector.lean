import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Determinant

/-! # A small vector in a rational lattice of covolume one

Apply Minkowski to the inverse image of a cube for the standard integer
lattice. This avoids any choice of a fundamental domain for the given lattice.
-/
namespace ACSP.Arithmetic.SmallVector
open MeasureTheory Metric Module Matrix
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem real (f : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (det : f.det = 1) :
    ∃ z : I → ℤ, z ≠ 0 ∧ ∀ i, ‖f (fun j => (z j : ℝ)) i‖ < 2 := by
  let b := Pi.basisFun ℝ I
  have vol : volume (ZSpan.fundamentalDomain b) = 1 := by
    have e : Matrix.of b = (1 : Matrix I I ℝ) := by
      ext i j
      simp [b,Pi.single_apply,Matrix.one_apply,eq_comm]
    simp [ZSpan.volume_fundamentalDomain,e]
  have bound : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (I → ℝ) <
      volume (f ⁻¹' ball 0 2) := by
    rw [Measure.addHaar_preimage_linearMap volume (by rw [det]; exact one_ne_zero),
      Real.volume_pi_ball _ (by norm_num : (0 : ℝ) < 2),vol,det,finrank_pi]
    norm_num
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) Fintype.card_ne_zero
  have symm : ∀ x ∈ f ⁻¹' ball 0 2, -x ∈ f ⁻¹' ball 0 2 := by
    simp [Set.mem_preimage,mem_ball,dist_zero_right]
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  obtain ⟨x,nx,hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) symm ((convex_ball _ _).linear_preimage f) bound
  have hx' (i) : ∃ n : ℤ, (n : ℝ) = x.val i :=
    (b.mem_span_iff_repr_mem ℤ x.val).mp x.property i
  choose z hz using hx'
  refine ⟨z,?_,fun i => ?_⟩
  · intro e
    apply nx
    apply Subtype.ext
    exact (funext hz).symm.trans (by ext; simp [e])
  · rw [funext hz]
    exact (norm_le_pi_norm _ _).trans_lt (by simpa [mem_ball,dist_zero_right] using hx)

theorem rational (A : Matrix I I ℚ) (det : A.det = 1) :
    ∃ z : I → ℤ, z ≠ 0 ∧ ∀ i, |(A *ᵥ (fun j => (z j : ℚ))) i| < 2 := by
  let σ := algebraMap ℚ ℝ
  have h : LinearMap.det (Matrix.toLin' (σ.mapMatrix A)) = 1 := by
    rw [LinearMap.det_toLin',← σ.map_det,det,map_one]
  obtain ⟨z,nz,hz⟩ := real _ h
  refine ⟨z,nz,fun i => ?_⟩
  have t : |σ ((A *ᵥ fun j => (z j : ℚ)) i)| < 2 := by
    rw [σ.map_mulVec,← Real.norm_eq_abs]
    simp only [Function.comp_def,map_intCast]
    exact hz i
  simp only [σ,eq_ratCast] at t
  exact_mod_cast t

end ACSP.Arithmetic.SmallVector
