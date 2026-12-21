import ACSP.DiagonalAction

/-!
# Diagonal quaternionic forms at a split place

The same row coordinates give both the special linear subgroup
and the action of the full diagonal symplectic torus.
-/
namespace ACSP.Hermitian.QuaternionModel
open Sp SplitUnitary Matrix Module
open scoped Matrix
noncomputable section
variable {I P D : Type*} [Field P] [Ring D] [StarRing D] [Algebra P D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel P D)
    (d : I → Pˣ) (δ : D ≃ₐ[P] Two P) (adj : ∀ x, δ (star x) = adjugate (δ x))

theorem split_gram (i j : I) :
    δ ((B.hermitian d).h (Pi.basisFun D I i) (Pi.basisFun D I j)) =
    diagonalPair ((gramMatrix d).val i j) ((gramMatrix d).val j i) := by
  rw [gram_eq,← diagonalEmbedding_scalar δ,diagonalEmbedding_apply]
  by_cases e : i = j
  · rw [e]
  simp [gramMatrix,e,Ne.symm e]

def standardRows (adj : ∀ x, δ (star x) = adjugate (δ x)) :
    RowModel (B.hermitian d) P I :=
  model δ.toRingEquiv (Pi.basisFun D I) (gramMatrix d) (B.hermitian d) adj (B.split_gram d δ)

theorem split_left (g : GroupSp I P) (x : I → D) (r : Fin 2) (i : I) :
    δ (((B.standardRows d δ adj).equiv g).val x i) r 0 =
      act g ((B.standardRows d δ adj).rows x r) (.inl i) := by
  let R := B.standardRows d δ adj
  rw [← R.action_rows]
  exact (row_left δ.toRingEquiv d _ r i).symm

theorem split_right (g : GroupSp I P) (x : I → D) (r : Fin 2) (i : I) :
    (d i).val * δ (((B.standardRows d δ adj).equiv g).val x i) r 1 =
      act g ((B.standardRows d δ adj).rows x r) (.inr i) := by
  let R := B.standardRows d δ adj
  rw [← R.action_rows]
  exact (row_right δ.toRingEquiv d _ r i).symm

theorem torus_apply (a : I → Pˣ) (x : I → D) (i : I) :
    δ (((B.standardRows d δ adj).equiv (levi (gramMatrix a))).val x i) =
      δ (x i) * diagonalPair (a i).val (a i).inv := by
  ext r j
  fin_cases j
  · erw [split_left,torus_left]
    change (a i).val * row δ.toRingEquiv (Pi.basisFun D I) (gramMatrix d) x r (.inl i) = _
    rw [row_left]
    simp [Matrix.mul_apply,Fin.sum_univ_two,diagonalPair,mul_comm]
  · apply mul_left_cancel₀ (d i).ne_zero
    erw [split_right,torus_right]
    change (a i).inv * row δ.toRingEquiv (Pi.basisFun D I) (gramMatrix d) x r (.inr i) = _
    rw [row_right]
    simp [Matrix.mul_apply,Fin.sum_univ_two,diagonalPair,mul_left_comm,mul_comm]

theorem torus_basis (a : I → Pˣ) (i : I) :
    ((B.standardRows d δ adj).equiv (levi (gramMatrix a))).val (Pi.basisFun D I i) =
      diagonalEmbedding δ ((a i).val,(a i).inv) • Pi.basisFun D I i := by
  funext j
  apply δ.injective
  rw [torus_apply,Pi.smul_apply,smul_eq_mul,map_mul,diagonalEmbedding_apply]
  by_cases h : j = i
  · subst j
    simp [Pi.basisFun_apply]
  simp [Pi.basisFun_apply,h]

theorem torus_fixes (a : I → Pˣ) {i : I} (h : a i = 1) :
    ((B.standardRows d δ adj).equiv (levi (gramMatrix a))).val (Pi.basisFun D I i) =
      Pi.basisFun D I i := by
  rw [torus_basis,h]
  change diagonalEmbedding δ 1 • _ = _
  rw [map_one,one_smul]

theorem torus_negates (a : I → Pˣ) {i : I} (h : a i = -1) :
    ((B.standardRows d δ adj).equiv (levi (gramMatrix a))).val (Pi.basisFun D I i) =
      -Pi.basisFun D I i := by
  rw [torus_basis,h]
  change diagonalEmbedding δ (-1) • _ = _
  rw [map_neg,map_one,neg_one_smul]

end
end ACSP.Hermitian.QuaternionModel
