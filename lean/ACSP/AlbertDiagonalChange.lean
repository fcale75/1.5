import ACSP.AlbertProductEquiv

/-! # A change of the diagonal by squares

Conjugation by a scalar diagonal matrix respects products of octonion
matrices. The computation uses only bilinearity over the ground field. -/
namespace ACSP.Cayley.Double
open Matrix
noncomputable section
variable {K O : Type} [Field K] [NonAssocRing O] [Module K O] [StarRing O]
    {h k : Fin 3 → Kˣ} (S : ScalarStar K O) (t : Fin 3 → Kˣ)
    (rel : ∀ i, (h i).val = (k i).val * (t i).val ^ 2)

def conjugateDiagonal (rel : ∀ i, (h i).val = (k i).val * (t i).val ^ 2) :
    space h S →ₗ[K] space k S where
  toFun x := ⟨Matrix.of fun i j => ((t i).val / (t j).val) • x.val i j,by
    intro i j
    rw [Matrix.of_apply,Matrix.of_apply,S,← mul_smul,← mul_smul]
    have eq (i j : Fin 3) : (k i).val * ((t i).val / (t j).val) =
        ((t i).val * (t j).val)⁻¹ * (h i).val := by
      rw [rel]
      field_simp
    rw [eq,eq j i,mul_comm (t j).val,mul_smul,mul_smul,x.property i j]⟩
  map_add' x y := Subtype.ext (Matrix.ext fun i j => smul_add _ _ _)
  map_smul' a x := Subtype.ext (Matrix.ext fun i j => smul_comm _ a _)

def diagonalEquiv (rel : ∀ i, (h i).val = (k i).val * (t i).val ^ 2) :
    space h S ≃ₗ[K] space k S := by
  have rev (i : Fin 3) : (k i).val = (h i).val * ((t i)⁻¹).val ^ 2 := by
    rw [rel,Units.val_inv_eq_inv_val]
    field_simp
  refine LinearEquiv.ofLinearMap (conjugateDiagonal S t rel)
    (conjugateDiagonal S (fun i => (t i)⁻¹) rev) ?_ ?_
  all_goals
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext i j
    simp only [LinearMap.comp_apply,LinearMap.id_apply,conjugateDiagonal,LinearMap.coe_mk,
      AddHom.coe_mk,Matrix.of_apply,Units.val_inv_eq_inv_val,← mul_smul]
    convert one_smul K (x.val i j) using 2
    field_simp

variable [IsScalarTower K O O] [SMulCommClass K O O]

theorem diagonal_square (x : space h S) :
    diagonalEquiv S t rel (sq x) = sq (diagonalEquiv S t rel x) := by
  apply Subtype.ext
  ext i j
  change ((t i).val / (t j).val) • (x.val * x.val) i j =
    ((diagonalEquiv S t rel x).val * (diagonalEquiv S t rel x).val) i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = (((t i).val / (t a).val) • x.val i a) * (((t a).val / (t j).val) • x.val a j)
  rw [smul_mul_assoc,mul_smul_comm,← mul_smul]
  congr 1
  field_simp

theorem diagonal_jordan (x y : space h S) :
    diagonalEquiv S t rel (jordan x y) =
      jordan (diagonalEquiv S t rel x) (diagonalEquiv S t rel y) := by
  simp only [jordan,map_smul,map_sub,diagonal_square,map_add]

end
end ACSP.Cayley.Double
