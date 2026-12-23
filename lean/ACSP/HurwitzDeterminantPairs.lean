import ACSP.HurwitzSymplecticOrder

/-! # In dimension two a normalized pair is a matrix of determinant one -/
namespace ACSP.Hurwitz.SymplecticCount
open Matrix Sp
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
local notation "I" => Fin n ⊕ Fin n
local notation "V" => Vec (Fin n) F
local notation "M" => Matrix I I F

def area (F : Type) [Field F] : LinearMap.BilinForm F (Fin 2 → F) :=
  Matrix.toBilin' !![0,1;-1,0]

theorem area_eval (x y : Fin 2 → F) : area F x y = x 0 * y 1 - x 1 * y 0 := by
  simp [area,Matrix.toBilin'_apply,Fin.sum_univ_two,sub_eq_add_neg]

theorem area_nd : LinearMap.SeparatingLeft (area F) := by
  intro x h
  have a := h ![0,1]
  have b := h ![1,0]
  simp [area_eval] at a b
  funext i
  fin_cases i
  · exact a
  exact b

theorem area_rows (A : Matrix (Fin 2) (Fin 2) F) : area F (A 0) (A 1) = A.det := by
  rw [area_eval,Matrix.det_fin_two]

def twoRows (v : (Fin 2 → F) × (Fin 2 → F)) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![v.1,v.2]

def areaEquiv : Matrix.SpecialLinearGroup (Fin 2) F ≃ Pair (area F) where
  toFun g := ⟨(g.val 0,g.val 1),(area_rows g.val).trans g.property⟩
  invFun u := ⟨twoRows u.val,(area_rows (twoRows u.val)).symm.trans u.property⟩
  left_inv g := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> rfl
  right_inv _ := rfl

theorem special_order [Finite F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      ((Nat.card F)^2 - 1) * Nat.card F := by
  have h : Nat.card (Fin 2 → F) = (Nat.card F)^2 := by rw [Nat.card_fun,Nat.card_fin]
  rw [Nat.card_congr areaEquiv,pair_count _ area_nd (h.trans (pow_two _)),h]

end
end ACSP.Hurwitz.SymplecticCount
