import ACSP.ShearBasis

/-! # Moving two nonzero diagonal entries to prescribed positions -/
namespace ACSP.Sp.PlaneTest
open Matrix Module
open scoped Matrix
variable {P I : Type*} [Field P] [Fintype I] [DecidableEq I]

theorem gram (M : Matrix I I P) (v : Basis I P (I → P))
    (orth : LinearMap.IsOrthoᵢ M.toBilin' v) :
    ∃ U : Matrix I I P, IsUnit U ∧ Uᵀ * M * U =
      diagonal (fun i => M.toBilin' (v i) (v i)) := by
  let b := Pi.basisFun P I
  let U := b.toMatrix v
  have unit : IsUnit U :=
    ⟨⟨U,v.toMatrix b,by unfold U; rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self],
      by unfold U; rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self]⟩,rfl⟩
  refine ⟨U,unit,?_⟩
  have e (i j : I) : (Uᵀ * M * U) i j = M.toBilin' (v i) (v j) := by
    simp only [Matrix.mul_apply,Matrix.toBilin'_apply,transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [U,b,Basis.toMatrix_apply]
  ext i j
  rw [e]
  by_cases h : i = j
  · subst j; rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]
    exact orth h

theorem reindex {ι ι' : Type*} (M : Matrix I I P) (v : Basis ι P (I → P))
    (orth : LinearMap.IsOrthoᵢ M.toBilin' v) (e : ι ≃ ι') :
    LinearMap.IsOrthoᵢ M.toBilin' (v.reindex e) := by
  intro i j ne
  change M.toBilin' (v.reindex e i) (v.reindex e j) = 0
  rw [Basis.reindex_apply,Basis.reindex_apply]
  exact orth (e.symm.injective.ne ne)

theorem reorder (a b : I) (ab : a ≠ b) (d : I → P) [DecidableEq P]
    (card : 1 < Fintype.card {i // d i ≠ 0}) :
    ∃ r : Equiv.Perm I, d (r a) ≠ 0 ∧ d (r b) ≠ 0 := by
  obtain ⟨i,j,ne⟩ := Fintype.one_lt_card_iff.mp card
  let s := Equiv.swap a i.val
  have h : a ≠ s.symm j.val := by
    intro he
    have eq := congrArg s he
    simp [s] at eq
    exact ne (Subtype.ext eq)
  let r := (Equiv.swap b (s.symm j.val)).trans s
  have r0 : r a = i.val := by
    simp only [r,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ab h]
    exact Equiv.swap_apply_left _ _
  have r1 : r b = j.val := by simp [r]
  exact ⟨r,by rw [r0]; exact i.property,by rw [r1]; exact j.property⟩

theorem diagonalize [NeZero (2 : P)] (a b : I) (ab : a ≠ b) (M : Matrix I I P) (sym : M.IsSymm) (high : 1 < M.rank) :
    ∃ (U : GL I P) (d : I → P), d a ≠ 0 ∧ d b ≠ 0 ∧
      U.valᵀ * M * U.val = diagonal d := by
  classical
  let _ : Invertible (2 : P) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨w,hw⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (Matrix.isSymm_toBilin'_iff_isSymm.mpr sym))
  let e := (finCongr (show finrank P (I → P) = Fintype.card I by simp)).trans (Fintype.equivFin I).symm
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
  obtain ⟨r,h0,h1⟩ := reorder a b ab d card
  obtain ⟨A,ua,eA⟩ := gram M (v.reindex r.symm) (reindex M v orth r.symm)
  obtain ⟨U,rfl⟩ := ua
  refine ⟨U,d ∘ r,h0,h1,?_⟩
  rw [eA]
  apply congrArg diagonal
  funext l
  simp [d]

end ACSP.Sp.PlaneTest
