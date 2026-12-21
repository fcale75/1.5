import ACSP.ShearTrace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Diagonalizing a frequency of rank at least two

The change of basis is allowed to depend on the full frequency. The
last identity gives the corresponding shear coordinates under the
trace pairing.
-/
namespace ACSP.Shear
open Matrix Module
open scoped Matrix

variable {P : Type*} [Field P]

theorem gram (M : Mat P) (v : Basis (Fin 3) P (Fin 3 → P))
    (orth : LinearMap.IsOrthoᵢ M.toBilin' v) :
    ∃ U : Mat P, IsUnit U ∧ Uᵀ * M * U =
      diagonal (fun i => M.toBilin' (v i) (v i)) := by
  let b := Pi.basisFun P (Fin 3)
  let U := b.toMatrix v
  have unit : IsUnit U :=
    ⟨⟨U,v.toMatrix b,by unfold U; rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self],
      by unfold U; rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self]⟩,rfl⟩
  refine ⟨U,unit,?_⟩
  have e (i j : Fin 3) : (Uᵀ * M * U) i j = M.toBilin' (v i) (v j) := by
    simp only [Matrix.mul_apply,Matrix.toBilin'_apply,transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [U,b,Basis.toMatrix_apply]
  ext i j
  rw [e]
  by_cases h : i = j
  · subst j; rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]
    exact orth h

theorem reindex {ι ι' : Type*} (M : Mat P) (v : Basis ι P (Fin 3 → P))
    (orth : LinearMap.IsOrthoᵢ M.toBilin' v) (e : ι ≃ ι') :
    LinearMap.IsOrthoᵢ M.toBilin' (v.reindex e) := by
  intro i j ne
  change M.toBilin' (v.reindex e i) (v.reindex e j) = 0
  rw [Basis.reindex_apply,Basis.reindex_apply]
  exact orth (e.symm.injective.ne ne)

theorem reorder (d : Fin 3 → P) [DecidableEq P]
    (card : 1 < Fintype.card {i // d i ≠ 0}) :
    ∃ r : Equiv.Perm (Fin 3), d (r 0) ≠ 0 ∧ d (r 1) ≠ 0 := by
  obtain ⟨i,j,ne⟩ := Fintype.one_lt_card_iff.mp card
  let s := Equiv.swap (0 : Fin 3) i.val
  have h : (0 : Fin 3) ≠ s.symm j.val := by
    intro he
    have eq := congrArg s he
    simp [s] at eq
    exact ne (Subtype.ext eq)
  let r := (Equiv.swap (1 : Fin 3) (s.symm j.val)).trans s
  have r0 : r 0 = i.val := by
    simp only [r,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) h]
    exact Equiv.swap_apply_left _ _
  have r1 : r 1 = j.val := by simp [r]
  exact ⟨r,by rw [r0]; exact i.property,by rw [r1]; exact j.property⟩

theorem diagonalize [NeZero (2 : P)] (M : Mat P) (sym : M.IsSymm) (high : 1 < M.rank) :
    ∃ (U : Mat P) (a b c : P), IsUnit U ∧ a ≠ 0 ∧ b ≠ 0 ∧ Uᵀ * M * U = D a b c := by
  classical
  let _ : Invertible (2 : P) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨w,hw⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (Matrix.isSymm_toBilin'_iff_isSymm.mpr sym))
  let e := finCongr (show finrank P (Fin 3 → P) = 3 by simp)
  let v := w.reindex e
  have orth := reindex M w hw e
  let d := fun i => M.toBilin' (v i) (v i)
  obtain ⟨U,hu,hU⟩ := gram M v orth
  have det := (Matrix.isUnit_iff_isUnit_det U).mp hu
  have card : 1 < Fintype.card {i // d i ≠ 0} := by
    rw [← Matrix.rank_diagonal,show diagonal d = _ from hU.symm,
      rank_mul_eq_left_of_isUnit_det _ _ det,
      rank_mul_eq_right_of_isUnit_det _ _ (by rwa [det_transpose])]
    exact high
  obtain ⟨r,h0,h1⟩ := reorder d card
  obtain ⟨A,ua,eA⟩ := gram M (v.reindex r.symm) (reindex M v orth r.symm)
  refine ⟨A,d (r 0),d (r 1),d (r 2),ua,h0,h1,?_⟩
  rw [eA]
  apply congrArg diagonal
  funext l
  fin_cases l <;> simp [d]

theorem trace_change (M U B : Mat P) :
    trace (M * (U * B * Uᵀ)) = trace ((Uᵀ * M * U) * B) := by
  rw [trace_mul_cycle',← Matrix.mul_assoc,← Matrix.mul_assoc]

end ACSP.Shear
