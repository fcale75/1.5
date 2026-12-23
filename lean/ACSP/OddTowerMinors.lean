import ACSP.OddTowerFiber

/-! # The nonzero row of a symmetric matrix of rank one in any dimension -/
namespace ACSP.Sp.PlaneTest
open Matrix

variable {I : Type*} [DecidableEq I] [Fintype I] {P : Type*} [Field P] {M : Matrix I I P}

omit [DecidableEq I] in
theorem minor (rank : M.rank ≤ 1) (i j r s : I) :
    M i j * M r s = M i s * M r j := by
  let A := M.submatrix ![i,r] ![j,s]
  have bound : A.rank ≤ 1 := (rank_submatrix_le _ _ _).trans rank
  have det : A.det = 0 := by
    by_contra h
    rw [Matrix.rank_of_det_ne_zero h] at bound
    simp at bound
  rw [det_fin_two,sub_eq_zero] at det
  exact det

omit [DecidableEq I] in
theorem pivot (rank : M.rank ≤ 1) (sym : M.IsSymm) (nz : M ≠ 0) :
    ∃ i, M i i ≠ 0 := by
  by_contra! no
  apply nz
  ext i j
  have eq := minor rank i j j i
  rw [sym.apply i j,no,no,mul_zero] at eq
  exact (mul_eq_zero.mp eq).elim id id

omit [DecidableEq I] in
theorem column (rank : M.rank ≤ 1) (sym : M.IsSymm) (r : I) (nr : M r r ≠ 0) :
    let x := fun i => M i r / M r r
    x r = 1 ∧ ∀ i j, M i j = M r r * x i * x j := by
  refine ⟨div_self nr,fun i j => ?_⟩
  dsimp only
  have h := minor rank i j r r
  rw [sym.apply j r] at h
  field_simp
  exact h

omit [DecidableEq I] in
theorem rank_one (rank : M.rank ≤ 1) (sym : M.IsSymm) (nz : M ≠ 0)
    {C : Type*} (c : C → P) (reps : ∀ a : P, a ≠ 0 → ∃ l u, u ≠ 0 ∧ a = c l * u^2) :
    ∃ l, ∃ x : I → P, x ≠ 0 ∧ ∀ i j, M i j = c l * x i * x j := by
  obtain ⟨r,nr⟩ := pivot rank sym nz
  obtain ⟨l,u,nu,eq⟩ := reps _ nr
  obtain ⟨one,form⟩ := column rank sym r nr
  refine ⟨l,fun i => u * (M i r / M r r),?_,fun i j => ?_⟩
  · intro z
    have e := congrFun z r
    exact nu (by simpa only [one,mul_one,Pi.zero_apply] using e)
  · exact (form i j).trans (by rw [eq]; ring)

def testRow (r j : I) (a : P) : Matrix I I P := single r j a + single j r a

omit [Fintype I] in
theorem row_symmetric (r j : I) (a : P) : (testRow r j a).IsSymm := by
  rw [Matrix.IsSymm,testRow,transpose_add,transpose_single,transpose_single,add_comm]

theorem row_trace (sym : M.IsSymm) (r j : I) (a : P) :
    trace (M * testRow r j a) = a * (2 * M r j) := by
  rw [testRow,Matrix.mul_add,trace_add,trace_mul_comm,trace_single_mul,
    trace_mul_comm,trace_single_mul,sym.apply r j,smul_eq_mul]
  ring

theorem determined [NeZero (2 : P)] {N : Matrix I I P} (rs : M.rank ≤ 1) (rt : N.rank ≤ 1)
    (sm : M.IsSymm) (sn : N.IsSymm) (r : I) (pivot : N r r ≠ 0)
    {L : Type*} [Group L] {ψ : P → L} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ y, ψ y ≠ 1)
    (eq : ∀ j a, ψ (trace (M * testRow r j a)) = ψ (trace (N * testRow r j a))) : M = N := by
  have same (j : I) : M r j = N r j := by
    apply mul_left_cancel₀ (NeZero.ne (2 : P))
    apply Shear.pair_separates add nt
    intro a
    rw [← row_trace sm,← row_trace sn]
    exact eq j a
  ext i j
  apply mul_right_cancel₀ pivot
  rw [← same r,minor rs,same,same,sm.apply r i,same,← sn.apply r i,minor rt]

end ACSP.Sp.PlaneTest

