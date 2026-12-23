import ACSP.HurwitzLevelDescent

/-!
# Short columns up to conjugation

For a reduced column (a,b,c) record the two norms A = N(a),
B = N(b) and the product q = c ā. Its three imaginary coordinates
are bounded in absolute value by N(c)/2. The following table is
a list of possible profiles up to conjugation by a Hurwitz unit.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

def profile : Fin 11 → ℤ × ℤ × Q :=
  ![(1,0,i+j),
    (1,0,i+j+k),
    (1,0,i+j-k),
    (1,1,halves (-1) 3 1 1),
    (1,1,halves (-1) (-3) 1 1),
    (1,0,i+i),
    (1,2,-1+i+j+k),
    (1,2,-1+i+j-k),
    (2,0,i+i+j+j),
    (3,0,i+i+j+j+k+k),
    (3,0,-i-i+j+j+k+k)]

abbrev Listed (A B : ℤ) (q : Q) : Prop :=
  ∃ t : Fin 11, (profile t).1 = A ∧ (profile t).2.1 = B ∧
    ∃ l : Fin 12, rep l * (profile t).2.2 * star (rep l) = q

def delta (r : Fin 9) : ℤ := (r.val : ℤ) - 4

abbrev Table (n A : ℤ) : Prop :=
  ∀ b : Fin 3, ∀ r s t : Fin 9,
    let B : ℤ := b.val
    let x := delta r
    let y := delta s
    let z := delta t
    2*B ≤ n → |x| ≤ n → |y| ≤ n → |z| ≤ n →
    B^2 + x^2 + y^2 + z^2 = 4*n*A → Listed A B (halves (-B) x y z)

set_option maxHeartbeats 4000000
set_option Elab.async false

theorem table_two : Table 2 1 := by decide +kernel
theorem table_three_one : Table 3 1 := by decide +kernel
theorem table_three_two : Table 3 2 := by decide +kernel
theorem table_four_one : Table 4 1 := by decide +kernel
theorem table_four_two : Table 4 2 := by decide +kernel
theorem table_four_three : Table 4 3 := by decide +kernel

theorem all_tables {n A : ℤ} (h : 2 ≤ n) (k : n ≤ 4) (a : 1 ≤ A) (b : A < n) :
    Table n A := by
  have e : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases e with rfl | rfl | rfl
  · rw [show A = 1 by omega]; exact table_two
  · rcases show A = 1 ∨ A = 2 by omega with rfl | rfl
    · exact table_three_one
    exact table_three_two
  rcases show A = 1 ∨ A = 2 ∨ A = 3 by omega with rfl | rfl | rfl
  · exact table_four_one
  · exact table_four_two
  exact table_four_three


end
end ACSP.Hurwitz.Arithmetic
