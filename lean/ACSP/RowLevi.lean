import ACSP.SplitPairing

/-!
# The split special unitary subgroup is the Siegel Levi of determinant one

Use the same quaternionic basis and Gram matrix for both groups.
On the first column the action is X. On the second it is Y until
the change of coordinates by G, after which it is X⁻ᵀ.
-/
namespace ACSP.SplitUnitary
open Matrix Module Hermitian Hermitian.Form Sp
open scoped Matrix
noncomputable section

variable {P D V : Type*} [Field P] [Ring D] [AddCommGroup V] [Module D V]
    (δ : D ≃+* Two P) (b : Basis (Fin 3) D V) (G : GL (Fin 3) P)
    (ι : P × P →+* D) (diag : ∀ z, δ (ι z) = diagonalPair z.1 z.2)

theorem block_basis (i j : Fin 2) (l : Fin 3) :
    block δ b (b l) i j = Pi.single l ((1 : Two P) i j) := by
  funext a
  unfold block coeff
  rw [b.equivFun_self,Pi.single_apply]
  by_cases e : l = a
  · rw [e,ite_eq_left rfl,ite_eq_left rfl,map_one]
  rw [ite_eq_right e,ite_eq_right (Ne.symm e),map_zero]
  rfl

include diag in
theorem column_blocks (M : SpecialLinearGroup (Fin 3) (P × P)) (l : Fin 3) (r : Fin 2) :
    block δ b (columnAction ι b M (b l)) r 0 =
      (left M).val *ᵥ block δ b (b l) r 0 ∧
    block δ b (columnAction ι b M (b l)) r 1 =
      (right M).val *ᵥ block δ b (b l) r 1 := by
  have h (i : Fin 3) : coeff δ b (columnAction ι b M (b l)) i =
      diagonalPair ((left M).val i l) ((right M).val i l) := by
    change δ (b.equivFun (columnsMap ι b M (b l)) i) = _
    rw [coordinate,diag]
    rfl
  rw [block_basis,block_basis]
  constructor <;> funext i <;> fin_cases r <;>
    simp [block,h,diagonalPair,Matrix.one_apply]

include diag in
theorem row_levi (X : SpecialLinearGroup (Fin 3) P) (l : Fin 3) (r : Fin 2) :
    row δ b G (columnAction ι b (graph G X) (b l)) r =
      act (levi (SpecialLinearGroup.toGL X)) (row δ b G (b l) r) := by
  obtain ⟨hx,hy⟩ := column_blocks δ b ι diag (graph G X) l r
  rw [left_graph] at hx
  rw [right_graph] at hy
  unfold row
  rw [hx,hy,mulVec_mulVec,dual_eq,← mulVec_mulVec]
  change _ = (fromBlocks X.val 0 0 (X⁻¹).valᵀ) *ᵥ _
  rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
  rfl

variable [StarRing D] (H : Form D V) (C : Coordinates H ι b G)
    (adj : ∀ a, δ (star a) = adjugate (δ a))

include C diag in
theorem local_gram (i j : Fin 3) :
    δ (H.h (b i) (b j)) = diagonalPair (G.val i j) (G.val j i) := by
  rw [C.gram,diag]

def splitting (C : Coordinates H ι b G) (adj : ∀ a, δ (star a) = adjugate (δ a))
    (diag : ∀ z, δ (ι z) = diagonalPair z.1 z.2) :
    GroupSp (Fin 3) P ≃* H.group :=
  (model δ b G H adj (local_gram δ b G ι diag H C)).equiv

theorem levi_compatibility (X : SpecialLinearGroup (Fin 3) P) :
    splitting δ b G ι H C adj diag (levi (SpecialLinearGroup.toGL X)) = C.inclusion X := by
  let R := model δ b G H adj (local_gram δ b G ι diag H C)
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply b.ext
  intro l
  apply R.rows.injective
  funext r
  change R.rows ((R.action _).val (b l)) r = R.rows (columnAction ι b (graph G X) (b l)) r
  rw [R.action_rows]
  exact (row_levi δ b G ι diag X l r).symm

end
end ACSP.SplitUnitary
