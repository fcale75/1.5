import ACSP.ShearBasis

/-!
# Rank one and the first row of a shear character

A nonzero diagonal entry determines a rank-one symmetric matrix from
its corresponding row. The same information is obtained by testing the
character on symmetric elementary matrices in that row and column.
-/
namespace ACSP.Shear
open Matrix

variable {P : Type*} [Field P] {M : Mat P}

theorem minor (rank : M.rank ≤ 1) (i j r s : Fin 3) :
    M i j * M r s = M i s * M r j := by
  let A := M.submatrix ![i,r] ![j,s]
  have bound : A.rank ≤ 1 := (rank_submatrix_le _ _ _).trans rank
  have det : A.det = 0 := by
    by_contra h
    rw [Matrix.rank_of_det_ne_zero h] at bound
    simp at bound
  rw [det_fin_two,sub_eq_zero] at det
  exact det

theorem pivot (rank : M.rank ≤ 1) (sym : M.IsSymm) (nz : M ≠ 0) :
    ∃ i, M i i ≠ 0 := by
  by_contra! no
  apply nz
  ext i j
  have eq := minor rank i j j i
  rw [sym.apply i j,no,no,mul_zero] at eq
  exact (mul_eq_zero.mp eq).elim id id

theorem column (rank : M.rank ≤ 1) (sym : M.IsSymm) (r : Fin 3) (nr : M r r ≠ 0) :
    let x := fun i => M i r / M r r
    x r = 1 ∧ ∀ i j, M i j = M r r * x i * x j := by
  refine ⟨div_self nr,fun i j => ?_⟩
  dsimp only
  have h := minor rank i j r r
  rw [sym.apply j r] at h
  field_simp
  exact h

theorem rank_one (rank : M.rank ≤ 1) (sym : M.IsSymm) (nz : M ≠ 0)
    {C : Type*} (c : C → P) (reps : ∀ a : P, a ≠ 0 → ∃ l u, u ≠ 0 ∧ a = c l * u^2) :
    ∃ l, ∃ x : Fin 3 → P, x ≠ 0 ∧ ∀ i j, M i j = c l * x i * x j := by
  obtain ⟨r,nr⟩ := pivot rank sym nz
  obtain ⟨l,u,nu,eq⟩ := reps _ nr
  obtain ⟨one,form⟩ := column rank sym r nr
  refine ⟨l,fun i => u * (M i r / M r r),?_,fun i j => ?_⟩
  · intro z
    have e := congrFun z r
    exact nu (by simpa only [one,mul_one,Pi.zero_apply] using e)
  · exact (form i j).trans (by rw [eq]; ring)

def row (r j : Fin 3) (a : P) : Mat P := single r j a + single j r a

theorem row_symmetric (r j : Fin 3) (a : P) : (row r j a).IsSymm := by
  rw [Matrix.IsSymm,row,transpose_add,transpose_single,transpose_single,add_comm]

theorem row_trace (sym : M.IsSymm) (r j : Fin 3) (a : P) :
    trace (M * row r j a) = a * (2 * M r j) := by
  rw [row,Matrix.mul_add,trace_add,trace_mul_comm,trace_single_mul,
    trace_mul_comm,trace_single_mul,sym.apply r j,smul_eq_mul]
  ring

theorem pair_separates {L : Type*} [Group L] {ψ : P → L}
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ y, ψ y ≠ 1)
    {u v : P} (eq : ∀ a, ψ (a*u) = ψ (a*v)) : u = v := by
  by_contra ne
  obtain ⟨y,ny⟩ := nt
  let a := y/(u-v)
  have e : y + a*v = a*u := by
    have h : a*(u-v) = y := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
    rw [mul_sub] at h
    exact eq_sub_iff_add_eq.mp h.symm
  have h := eq a
  rw [← e,add] at h
  exact ny (mul_right_cancel (h.trans (one_mul _).symm))

theorem determined [NeZero (2 : P)] {N : Mat P} (rs : M.rank ≤ 1) (rt : N.rank ≤ 1)
    (sm : M.IsSymm) (sn : N.IsSymm) (r : Fin 3) (pivot : N r r ≠ 0)
    {L : Type*} [Group L] {ψ : P → L} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ y, ψ y ≠ 1)
    (eq : ∀ j a, ψ (trace (M * row r j a)) = ψ (trace (N * row r j a))) : M = N := by
  have same (j : Fin 3) : M r j = N r j := by
    apply mul_left_cancel₀ (NeZero.ne (2 : P))
    apply pair_separates add nt
    intro a
    rw [← row_trace sm,← row_trace sn]
    exact eq j a
  ext i j
  apply mul_right_cancel₀ pivot
  rw [← same r,minor rs,same,same,sm.apply r i,same,← sn.apply r i,minor rt]

end ACSP.Shear
