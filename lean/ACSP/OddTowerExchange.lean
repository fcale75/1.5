import ACSP.OddTowerMinors

/-!
# A translation and its conjugate by one coordinate Weyl element

Keep coordinate i nonzero. The matrix 1 + s Eij translates coordinate
j by s times coordinate i. The j-th Weyl element turns this into an
upper shear and commutes with all diagonal shears at i.
-/
namespace ACSP.Sp.PlaneTest
open Matrix
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {P : Type*} [Field P] {i j : I}

def exchange (P : Type*) [Field P] (j : I) : GroupSp I P :=
  let D : Matrix I I P := single j j 1
  have h : D.IsSymm := transpose_single _ _ _
  upper (-D) h.neg * lower D h * upper (-D) h.neg

theorem exchange_matrix (j : I) :
    let D : Matrix I I P := single j j 1
    (exchange P j).val = fromBlocks (1-D) (-D) D (1-D) := by
  intro D
  have e : D * D = D := by unfold D; rw [single_mul_single_same,one_mul]
  change fromBlocks 1 (-D) 0 1 * fromBlocks 1 0 D 1 * fromBlocks 1 (-D) 0 1 = _
  rw [fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_zero,e,add_zero,zero_add,Matrix.add_mul,neg_zero,
    add_neg_cancel,sub_eq_add_neg]
  rw [add_comm (-D)]

def shift (h : i ≠ j) (s : P) : GL I P := by
  let A : Matrix I I P := single i j s
  have sq : A * A = 0 := single_mul_single_of_ne _ _ _ _ h.symm _
  exact ⟨1+A,1-A,by rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,sq]; abel,
    by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,sq]; abel⟩

theorem shift_column (h : i ≠ j) (s : P) (u : (I → P)) :
    (shift h s).valᵀ *ᵥ u = Function.update u j (u j + s * u i) := by
  change (1 + single i j s : Matrix I I P)ᵀ *ᵥ u = _
  rw [transpose_add,transpose_one,transpose_single,add_mulVec,one_mulVec,single_mulVec]
  ext r
  by_cases e : r = j <;> simp [e]

theorem exchange_shift (h : i ≠ j) (s : P) :
    exchange P j * levi (shift h s) =
      upper (testRow i j s) (row_symmetric i j s) * exchange P j := by
  apply Subtype.ext
  change (exchange P j).val * fromBlocks (1+single i j s) 0 0 (1-single i j s)ᵀ =
    fromBlocks 1 (testRow i j s) 0 1 * (exchange P j).val
  rw [exchange_matrix,fromBlocks_multiply,fromBlocks_multiply]
  have z : (single j j 1 : Matrix I I P) * single i j s = 0 := single_mul_single_of_ne _ _ _ _ h.symm _
  have w : (single j i s : Matrix I I P) * single j j 1 = 0 := single_mul_single_of_ne _ _ _ _ h _
  simp only [transpose_sub,transpose_one,transpose_single,testRow,Matrix.mul_sub,
    Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_zero,Matrix.zero_mul,single_mul_single_same,
    z,w,mul_one,one_mul,zero_add,add_zero,sub_zero,neg_zero,fromBlocks_inj]
  repeat' first | constructor | abel

def centerMap (P : Type*) [Field P] (i : I) :
    Multiplicative P →* N I P where
  toFun z := n (single i i z.toAdd) (transpose_single _ _ _)
  map_one' := by apply block_inj; simp [block_one]
  map_mul' a b := by apply block_inj; simp [block_mul,single_add]; rfl

theorem exchange_center (h : i ≠ j) (a : Multiplicative P) :
    Commute (exchange P j) (centerMap P i a).val := by
  apply Subtype.ext
  change (exchange P j).val * fromBlocks 1 (single i i a.toAdd) 0 1 =
    fromBlocks 1 (single i i a.toAdd) 0 1 * (exchange P j).val
  rw [exchange_matrix,fromBlocks_multiply,fromBlocks_multiply]
  have z : (single j j 1 : Matrix I I P) * single i i a.toAdd = 0 := single_mul_single_of_ne _ _ _ _ h.symm _
  have w : (single i i a.toAdd : Matrix I I P) * single j j 1 = 0 := single_mul_single_of_ne _ _ _ _ h _
  simp [Matrix.mul_sub,Matrix.sub_mul,z,w,add_comm]

end ACSP.Sp.PlaneTest

