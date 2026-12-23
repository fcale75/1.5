import ACSP.HurwitzSimpleMatrices

/-!
# Verifying selected rows directly from the seventy relators

Take a single binary coordinate in one of the generator values,
set all other coordinates to zero, and apply the affine word to zero.
The specified output bits give one column of the selected rows.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

def affine (l m u x : ℕ) : Pair :=
  ⟨fun z => act l m z ^^^ x,fun z => act l u (z ^^^ x)⟩

def runWord (d : Data) (a b r : ℕ) :=
  let l := relations (affine d.logWidth d.a d.ai a) (affine d.logWidth d.b d.bi b)
  (l[r]?.getD d.left).f 0

def input (n j : ℕ) (g : Bool) : ℕ :=
  if j < n then (if g then 0 else 2^j) else (if g then 2^(j-n) else 0)

def compares (d : Data) (n : ℕ) (rows : List (ℕ × ℕ)) (j : ℕ) : Bool :=
  rows.all (fun x =>
    (runWord d (input n j false) (input n j true) (x.1 / n)).testBit (x.1 % n) == x.2.testBit j)

def testRows (d : Data) (n : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  rows.all (fun x => decide (x.1 / n < words.length ∧ x.1 % n < n)) &&
    (List.range (2*n)).all (compares d n rows)

def checkPart (d : Data) (n : ℕ) (rows : List (ℕ × ℕ)) (start len : ℕ) :=
  (((List.range (2*n)).drop start).take len).all (compares d n rows)

theorem addPart (d : Data) (n : ℕ) (rows : List (ℕ × ℕ)) (start len : ℕ)
    (h : checkPart d n rows start len = true)
    (t : ((List.range (2*n)).drop (start+len)).all (compares d n rows) = true) :
    ((List.range (2*n)).drop start).all (compares d n rows) = true := by
  rw [← List.drop_drop] at t
  unfold checkPart at h
  rw [← List.take_append_drop len ((List.range (2*n)).drop start),List.all_append,h,t]
  rfl

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

theorem rows_three : testRows (simpleData 3) 26 rowsThree = true := by decide +kernel

end ACSP.Hurwitz.Machine
