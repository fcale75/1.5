import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reading the index polynomial from a real congruence

For symmetric T the positive roots of det(tI + T), counted with
multiplicity, are the positive eigenvalues of -T. Sylvester's law
computes their number using any diagonalization by congruence.
-/
namespace ACSP.Inversion.Index
open Matrix QuadraticForm QuadraticMap
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem eval (w : I → ℝ) (X : Matrix I I ℝ) (x : I → ℝ) :
    weightedSumSquares ℝ w (X *ᵥ x) = x ⬝ᵥ (Xᵀ * diagonal w * X) *ᵥ x := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    weightedSumSquares_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal, smul_eq_mul, mul_left_comm]

theorem inertia {w z : I → ℝ} {X Y : Matrix I I ℝ} (ix : IsUnit X) (iy : IsUnit Y)
    (eq : Xᵀ * diagonal w * X = Yᵀ * diagonal z * Y) :
    {i | 0 < w i}.ncard = {i | 0 < z i}.ncard := by
  let e := X.toLinearEquiv' ix.invertible
  let f := Y.toLinearEquiv' iy.invertible
  have equiv : QuadraticMap.Equivalent (weightedSumSquares ℝ w) (weightedSumSquares ℝ z) := by
    refine ⟨⟨e.symm.trans f, ?_⟩⟩
    intro x
    change weightedSumSquares ℝ z (f (e.symm x)) = _
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    change weightedSumSquares ℝ z (Y *ᵥ y) = weightedSumSquares ℝ w (X *ᵥ y)
    rw [eval, eval, eq]
  rw [← sigPos_weightedSumSquares, sigPos_of_equiv_weightedSumSquares equiv]

def positiveRoots (P : Polynomial ℝ) : ℕ := (P.roots.filter (0 < ·)).card

theorem roots {T : Matrix I I ℝ} (h : T.IsHermitian) :
    positiveRoots T.charpoly = {i | 0 < h.eigenvalues i}.ncard := by
  unfold positiveRoots
  rw [h.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.filter_map,
    Multiset.card_map, ← Finset.filter_val, ← Finset.card_def, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

theorem count {w : I → ℝ} {T X : Matrix I I ℝ} (ix : IsUnit X)
    (eq : T = Xᵀ * diagonal w * X) :
    positiveRoots (-T).charpoly = {i | w i < 0}.ncard := by
  have h : (-T).IsHermitian := by
    apply Matrix.IsHermitian.neg
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, eq, transpose_mul,
      transpose_mul, diagonal_transpose, transpose_transpose, mul_assoc]
  let U : Matrix I I ℝ := h.eigenvectorUnitary.val
  have iu : IsUnit Uᵀ := (Matrix.isUnit_transpose _).mpr
    ⟨⟨U,star U,h.eigenvectorUnitary.property.2,h.eigenvectorUnitary.property.1⟩,rfl⟩
  have e : (Uᵀ)ᵀ * diagonal h.eigenvalues * Uᵀ = Xᵀ * diagonal (fun i => -w i) * X := by
    have s := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at s
    rw [transpose_transpose, ← diagonal_neg, mul_neg, neg_mul, ← eq]
    exact s.symm
  rw [roots h, inertia iu ix e]
  simp

end
end ACSP.Inversion.Index
