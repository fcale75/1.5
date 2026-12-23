import ACSP.HurwitzPlainThree
import ACSP.HurwitzSquareThree
import ACSP.HurwitzPlainFive
import ACSP.HurwitzSquareFive

/-!
# The other two twists of the even functions

Start with the point-mass formula for twist η. Multiply each
coefficient by η² for the untwisted action or by η for twist η².
At 3 the polynomial generator is η itself. At 5 it is t with η=t⁵.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor


def otherData (p : ℕ) (square : Bool) : Data :=
  if p = 3 then (if square then squareThree else plainThree)
  else (if square then squareFive else plainFive)

def changeTwist (p : ℕ) (square : Bool) (x : ℕ) : ℕ :=
  let d := Formula.degree p
  let e := (if p = 3 then 1 else 5) * (if square then 1 else 2)
  (List.range (count p / d)).foldl (fun s i =>
    let a := (x >>> (i*d)) &&& (2^d-1)
    s ^^^ (((Formula.times p)^[e]) a <<< (i*d))) 0

def otherColumn (p : ℕ) (square g : Bool) (i : ℕ) :=
  changeTwist p square (Formula.column p g i)

def compareTwists (p : ℕ) (square : Bool) : Bool :=
  (List.range (count p)).all (fun i => decide (∀ g : Bool,
    forwardColumn (otherData p square) g i =
    changeTwist p square (forwardColumn (data p) g i)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem twist_checks (p : ℕ) (hp : p = 3 ∨ p = 5) (square : Bool) :
    compareTwists p square = true := by
  rcases hp with rfl|rfl <;> cases square <;> decide +kernel

theorem other_column (p : ℕ) (hp : p = 3 ∨ p = 5) (square g : Bool)
    (i : ℕ) (hi : i < count p) :
    forwardColumn (otherData p square) g i = otherColumn p square g i := by
  have a := List.all_eq_true.mp (twist_checks p hp square) i (List.mem_range.mpr hi)
  rw [decide_eq_true_eq] at a
  have e : forwardColumn (data p) g i = Formula.column p g i := Formula.column_eq p hp g i hi
  rw [a g,e,otherColumn]

theorem other_checks (p : ℕ) (hp : p = 3 ∨ p = 5) (square : Bool) :
    checks (otherData p square) (count p) = true := by
  rcases hp with rfl|rfl <;> cases square
  · exact checksPlainThree
  · exact checksSquareThree
  · exact checksPlainFive
  exact checksSquareFive

open Module
noncomputable section
variable {n : ℕ} {V : Rep.{0} F H} (b : Basis (Fin n) F V)

def OtherFormula (p : ℕ) (square : Bool) : Prop :=
  ∀ g : Bool, ∀ i : Fin n, V.ρ (if g then B else A) (b i) =
    readBits b (otherColumn p square g i.val)

theorem other_action (p : ℕ) (hp : p = 3 ∨ p = 5) (square : Bool) (size : count p = n)
    (h : OtherFormula b p square) : Action V (otherData p square) (readBits b) := by
  have ck := other_checks p hp square
  rw [size] at ck
  apply of_columns V _ _ _ _ ck
  refine ⟨read_add b,read_trim b,?_,?_⟩
  · intro i hi
    change readBits b (forwardColumn (otherData p square) false i) = _
    rw [other_column p hp square false i (by omega),read_power b ⟨i,hi⟩]
    exact (h false ⟨i,hi⟩).symm
  intro i hi
  change readBits b (forwardColumn (otherData p square) true i) = _
  rw [other_column p hp square true i (by omega),read_power b ⟨i,hi⟩]
  exact (h true ⟨i,hi⟩).symm

end
end ACSP.Hurwitz.Machine
