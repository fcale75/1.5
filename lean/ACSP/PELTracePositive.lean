import ACSP.PELAdjointWeights
import Mathlib.LinearAlgebra.Trace

/-! # Positivity of the trace against the adjoint for a real scalar product -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
open Module
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : LinearMap.BilinForm ℝ V)

omit [FiniteDimensional ℝ V] in
theorem orthogonal_coefficient {I : Type} [Fintype I] (b : Basis I ℝ V)
    (orth : q.IsOrthoᵢ b) (i : I) (x : V) :
    q x (b i) = b.repr x i * q (b i) (b i) := by
  classical
  calc
    _ = q (∑ j, b.repr x j • b j) (b i) := by rw [b.sum_repr]
    _ = _ := by
      rw [map_sum,LinearMap.sum_apply,Finset.sum_eq_single i]
      · rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
      · intro j _ ne
        have h : q (b j) (b i) = 0 := orth ne
        rw [map_smul,LinearMap.smul_apply,h,smul_zero]
      simp

theorem trace_adjoint_positive (symm : q.IsSymm) (pos : ∀ x, x ≠ 0 → 0 < q x x)
    (X Y : Module.End ℝ V) (adj : ∀ x y, q (Y x) y = q x (X y)) (nz : X ≠ 0) :
    0 < LinearMap.trace ℝ V (Y * X) := by
  classical
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp symm)
  have coeff (i) :
      LinearMap.toMatrix b b (Y * X) i i = q (X (b i)) (X (b i)) / q (b i) (b i) := by
    rw [eq_div_iff (pos _ (b.ne_zero i)).ne',LinearMap.toMatrix_apply,
      ← orthogonal_coefficient q b hb,Module.End.mul_apply,adj]
  have some : ∃ i, X (b i) ≠ 0 := by
    by_contra! h
    exact nz (b.ext fun i => h i)
  rw [LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  apply Finset.sum_pos'
  · intro i _
    rw [Matrix.diag_apply,coeff]
    apply div_nonneg _ (pos _ (b.ne_zero i)).le
    by_cases z : X (b i) = 0
    · simp [z]
    exact (pos _ z).le
  obtain ⟨i,hi⟩ := some
  refine ⟨i,Finset.mem_univ _,?_⟩
  rw [Matrix.diag_apply,coeff]
  exact div_pos (pos _ hi) (pos _ (b.ne_zero i))

end
end ACSP.Picard.Sim.PEL

