import ACSP.HurwitzFrameCount

/-! # Reading the symplectic identity as the pairings of rows -/
namespace ACSP.Hurwitz.SymplecticCount
open Matrix Sp
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
local notation "I" => Fin n ⊕ Fin n
local notation "V" => Vec (Fin n) F
local notation "M" => Matrix I I F

def standard (F : Type) [Field F] (n : ℕ) : LinearMap.BilinForm F (Vec (Fin n) F) :=
  Matrix.toBilin' (Matrix.J (Fin n) F)

theorem standard_eval (x y : V) : standard F n x y = Sp.form x y :=
  Matrix.toBilin'_apply' _ _ _

theorem standard_alt : (standard F n).IsAlt := by
  intro x
  rw [standard_eval,Sp.alt]

theorem standard_nd : LinearMap.SeparatingLeft (standard F n) := by
  intro x h
  funext i
  have e := h (Matrix.J (Fin n) F *ᵥ Sp.basis F i)
  rw [standard_eval,Sp.skew,Sp.partner,neg_eq_zero] at e
  exact e

theorem row_entry (A : M) (i j : I) :
    (A * Matrix.J (Fin n) F * Aᵀ) i j = standard F n (A i) (A j) := by
  rw [standard_eval,Sp.form,dotProduct_mulVec]
  rfl

def rows (A : M) (i : Fin n) : V × V := (A (.inr i),A (.inl i))

theorem rows_iff (A : M) :
    A ∈ Matrix.symplecticGroup (Fin n) F ↔ Good (standard F n) (rows A) := by
  rw [SymplecticGroup.mem_iff]
  constructor
  · intro h i j
    simp only [rows,← row_entry,h]
    simp [Matrix.J,Matrix.one_apply]
  intro h
  apply Matrix.ext
  rintro (i|i) (j|j) <;> rw [row_entry]
  · exact (h i j).2.1
  · exact (h i j).2.2.2
  · exact (h i j).2.2.1
  exact (h i j).1

end
end ACSP.Hurwitz.SymplecticCount
