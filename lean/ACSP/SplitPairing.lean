import ACSP.SplitRows

/-!
# The Hermitian form in the two rows

The entry in the second column is the alternating pairing with
the first row of the second vector. The entry in the first column
is minus the pairing with its second row.
-/
namespace ACSP.SplitUnitary
open Matrix Module Hermitian Sp
open scoped Matrix
noncomputable section
variable {I P D V : Type*} [Fintype I] [DecidableEq I] [Field P] [Ring D]
    [AddCommGroup V] [Module D V]
    (δ : D ≃+* Two P) (b : Basis I D V) (G : GL I P)

def diagonalPair (a c : P) : Two P := !![a,0;0,c]

def summand (X Y : Two P) (a c : P) (r s : Fin 2) :=
  -(X r 0 * a * Y s 1) + X r 1 * c * Y s 0

theorem summand_entry (X Y : Two P) (a c : P) (r s : Fin 2) :
    (X * diagonalPair a c * adjugate Y) r s =
      if s = 0 then -summand X Y a c r 1 else summand X Y a c r 0 := by
  fin_cases s <;> simp [adjugate_fin_two,Matrix.mul_apply,diagonalPair,Fin.sum_univ_two,summand]
  ring

theorem pairing_sum (x y : V) (r s : Fin 2) :
    form (row δ b G x r) (row δ b G y s) =
      ∑ j, ∑ i, summand (coeff δ b x i) (coeff δ b y j) (G.val i j) (G.val j i) r s := by
  unfold row
  rw [form_pair,dotProduct_mulVec]
  simp only [summand,Finset.sum_add_distrib,Finset.sum_neg_distrib,dotProduct,vecMul,mulVec,
    Finset.sum_mul,block]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (G.val j i)]

variable [StarRing D] (H : Form D V)
    (adj : ∀ a, δ (star a) = adjugate (δ a))
    (gram : ∀ i j, δ (H.h (b i) (b j)) = diagonalPair (G.val i j) (G.val j i))

include adj gram in
theorem form_entry (x y : V) (r s : Fin 2) :
    δ (H.h x y) r s = if s = 0 then -form (row δ b G x r) (row δ b G y 1)
      else form (row δ b G x r) (row δ b G y 0) := by
  have h := H.gram_sum (b.equivFun x) (b.equivFun y) b b
  rw [← b.equivFun_symm_apply,← b.equivFun_symm_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply] at h
  rw [h,pairing_sum,pairing_sum]
  simp only [map_sum,Matrix.sum_apply,map_mul,adj,gram,summand_entry,coeff]
  split <;> simp

def model (adj : ∀ a, δ (star a) = adjugate (δ a))
    (gram : ∀ i j, δ (H.h (b i) (b j)) = diagonalPair (G.val i j) (G.val j i)) :
    RowModel H P I where
  δ := δ
  rows := rows δ b G
  scalar a x i := row_mul δ b G x a i
  pairing x y u v := by
    change _ ↔ ∀ i j, form (row δ b G x i) (row δ b G y j) =
      form (row δ b G u i) (row δ b G v j)
    constructor
    · intro h i j
      have eq (l : Fin 2) := congrArg (fun a => δ a i l) h
      fin_cases j
      · simpa [form_entry δ b G H adj gram] using eq 1
      · simpa [form_entry δ b G H adj gram] using eq 0
    intro h
    apply δ.injective
    ext i j
    rw [form_entry δ b G H adj gram,form_entry δ b G H adj gram,h,h]

end
end ACSP.SplitUnitary
