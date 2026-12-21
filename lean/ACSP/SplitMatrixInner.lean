import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Independence of the splitting used at an unramified place

Use the columns of the images of eᵢ₀. A nonzero entry in the image
of e₀₀ supplies a left inverse and hence a change of basis. -/
namespace ACSP.Arithmetic
open Matrix
noncomputable section
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

theorem matrix_inner (o : I) (φ : Matrix I I K ≃ₐ[K] Matrix I I K) :
    ∃ P : GL I K, ∀ A, φ A * P.val = P.val * A := by
  let E (i j : I) := single i j (1 : K)
  obtain ⟨p,q,h⟩ : ∃ p q, φ (E o o) p q ≠ 0 := by
    by_contra! z
    have e : φ (E o o) = φ 0 := by rw [map_zero]; exact Matrix.ext z
    have a := congrArg (fun M : Matrix I I K => M o o) (φ.injective e)
    simp [E] at a
  let P := Matrix.of (fun i j => φ (E j o) i q)
  let Q := Matrix.of (fun i j => (φ (E o o) p q)⁻¹ * φ (E o i) p j)
  have left : Q * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply,Q,P,Matrix.of_apply,mul_assoc,← Finset.mul_sum]
    rw [← Matrix.mul_apply,← map_mul]
    by_cases ij : i = j
    · subst j
      simp [E,single_mul_single_same,inv_mul_cancel₀ h]
    simp [E,single_mul_single_of_ne _ _ _ _ ij,ij]
  refine ⟨⟨P,Q,mul_eq_one_comm.mp left,left⟩,fun A => ?_⟩
  have col (j : I) : A * E j o = ∑ i, A i j • E i o := by
    ext u v
    by_cases vo : v = o
    · subst v
      simp [E,Matrix.sum_apply,Matrix.single_apply,Matrix.mul_apply]
    simp [E,Matrix.sum_apply,Matrix.mul_apply,Ne.symm vo]
  change φ A * P = P * A
  ext i j
  change (∑ k, φ A i k * φ (E j o) k q) = _
  rw [← Matrix.mul_apply,← map_mul,col,map_sum,Matrix.sum_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]
    rfl

end
end ACSP.Arithmetic
