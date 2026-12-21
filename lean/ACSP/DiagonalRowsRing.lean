import ACSP.SymplecticRowsDescent
import ACSP.QuaternionMatrixRing

/-! # Morita equivalence for a diagonal Hermitian form over the split algebra -/
namespace ACSP.Hermitian.ScalarPoints
open Matrix
open scoped Matrix Quaternion
noncomputable section
variable {K R I : Type} [Field K] [CommRing R] {a b : K} {s : K →+* R}
    (d : I → Kˣ) (δ : Coeff a b s ≃ₐ[R] Two R)

def row (x : I → Coeff a b s) (i : Fin 2) : Vec I R :=
  Sum.elim (fun l => δ (x l) i 0) (fun l => s (d l).val * δ (x l) i 1)

def rows : (I → Coeff a b s) ≃+ (Fin 2 → Vec I R) where
  toFun := row d δ
  invFun v l := δ.symm (Matrix.of fun i j =>
    if j = 0 then v i (.inl l) else s (d l).inv * v i (.inr l))
  left_inv x := by
    funext l
    apply δ.injective
    rw [AlgEquiv.apply_symm_apply]
    ext i j
    fin_cases j
    · rfl
    change s (d l).inv * (s (d l).val * δ (x l) i 1) = _
    rw [← mul_assoc,← map_mul,Units.inv_val,map_one,one_mul]
    rfl
  right_inv v := by
    funext i j
    rcases j with l|l
    · simp [row]
    simp [row,← mul_assoc,← map_mul]
  map_add' x y := by
    funext i j
    rcases j with l|l <;> simp [row,mul_add]

theorem scalar_row (z : Coeff a b s) (x : I → Coeff a b s) (i : Fin 2) :
    rows d δ (z • x) i = ∑ j, δ z i j • rows d δ x j := by
  funext l
  rcases l with l|l <;>
    simp [rows,row,Matrix.mul_apply,Fin.sum_univ_two]
  ring

variable [Fintype I] [DecidableEq I] (adj : ∀ x, δ (star x) = adjugate (δ x))

include adj in
theorem entry (x y : I → Coeff a b s) (i j : Fin 2) :
    δ ((diagonal a b s d).h x y) i j =
    if j = 0 then -form (row d δ x i) (row d δ y 1)
      else form (row d δ x i) (row d δ y 0) := by
  simp only [diagonal,map_sum,Matrix.sum_apply,map_mul,adj,AlgEquiv.commutes,row,
    form_pair,dotProduct,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  split
  · subst j
    apply Finset.sum_congr rfl
    intro l _
    simp [Algebra.algebraMap_eq_smul_one,Matrix.mul_apply,Fin.sum_univ_two,adjugate_fin_two]
    ring
  · rename_i ne
    have e : j = 1 := by fin_cases j <;> simp_all
    subst j
    apply Finset.sum_congr rfl
    intro l _
    simp [Algebra.algebraMap_eq_smul_one,Matrix.mul_apply,Fin.sum_univ_two,adjugate_fin_two]
    ring

def rowModel (adj : ∀ x, δ (star x) = adjugate (δ x)) :
    RowModel (diagonal a b s d) R I where
  δ := δ.toRingEquiv
  rows := rows d δ
  scalar := scalar_row d δ
  pairing x y u v := by
    change _ ↔ ∀ i j, form (row d δ x i) (row d δ y j) = form (row d δ u i) (row d δ v j)
    constructor
    · intro h i j
      have eq (l : Fin 2) := congrArg (fun z => δ z i l) h
      fin_cases j
      · simpa [entry d δ adj] using eq 1
      · simpa [entry d δ adj] using eq 0
    intro h
    apply δ.injective
    ext i j
    rw [entry d δ adj,entry d δ adj,h,h]

end
end ACSP.Hermitian.ScalarPoints
