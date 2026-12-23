import ACSP.HurwitzLargeSolution

/-!
# Columns for the extension at 5

The bottom four bits of the input are the mass at zero. The high
four bits are the kernel line. For the intervening coordinates take
the corresponding entry of the inverse applied to the mass at zero.
Fourth powers send the additive character to its inverse. Since the
inverse matrix already contains the inverse cubic twist and fourth
powers fix that twist, multiply by the square of the twist.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor


def product16 (x y : ℕ) : ℕ :=
  (List.range 4).foldl (fun a i =>
    if y.testBit i then a ^^^ ((Formula.times 5)^[i]) x else a) 0

def fourth16 (x : ℕ) : ℕ :=
  let y := product16 x x
  product16 y y

def inverseMass (g : Bool) : ℕ := act 8 (if g then five.bi else five.ai) 1

def extraEntry (g : Bool) (j : ℕ) : ℕ :=
  if j = 0 then product16 (Formula.root 5 5) (if g then 0 else 6)
  else if j = 63 then Formula.root 5 5
  else product16 (Formula.root 5 10) (fourth16 ((inverseMass g >>> (4*j)) &&& 15))

def extraColumn (g : Bool) (i : ℕ) : ℕ :=
  product16 (extraEntry g (i/4)) (2^(i%4)) <<< 252

def largeColumn (g : Bool) (i : ℕ) : ℕ :=
  (if i < 252 then Formula.column 5 g i else 0) ^^^ extraColumn g i

def testExtra (i : ℕ) : Bool :=
  decide (∀ g : Bool, forwardColumn large g i =
    ((if i < 252 then forwardColumn five g i else 0) ^^^ extraColumn g i))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem all_extra : (List.range 256).all testExtra = true := by decide +kernel

theorem large_column (g : Bool) (i : ℕ) (hi : i < 256) :
    forwardColumn large g i = largeColumn g i := by
  have e := List.all_eq_true.mp all_extra i (List.mem_range.mpr hi)
  rw [testExtra,decide_eq_true_eq] at e
  rw [e g,largeColumn]
  by_cases t : i < 252
  · have eq : forwardColumn five g i = Formula.column 5 g i :=
      Formula.column_eq 5 (.inr rfl) g i t
    simp only [t,↓reduceIte,eq]
  simp only [t,↓reduceIte]

open Module
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {W : Rep.{0} k H}
    (read : ℕ → W)

def LargeFormula : Prop :=
  ∀ g : Bool, ∀ i < 256, W.ρ (if g then B else A) (read (2^i)) =
    read (largeColumn g i)

omit [CharP k 2] in
theorem large_action (add : ∀ x y, read (x ^^^ y) = read x + read y)
    (trim : ∀ x, read (x &&& (2^256-1)) = read x)
    (h : LargeFormula (W := W) read) : Action W large read := by
  apply of_columns W _ _ _ _ large_checks
  refine ⟨add,trim,?_,?_⟩
  · intro i hi
    change read (forwardColumn large false i) = _
    rw [large_column false i hi]
    exact (h false i hi).symm
  intro i hi
  change read (forwardColumn large true i) = _
  rw [large_column true i hi]
  exact (h true i hi).symm

theorem large_lift (add : ∀ x y, read (x ^^^ y) = read x + read y)
    (trim : ∀ x, read (x &&& (2^256-1)) = read x)
    (h : LargeFormula (W := W) read) :
    ∃ z : (stack W).ker, z.val false = 0 ∧ z.val true = read five.shift :=
  ⟨⟨assignment W large read,LinearMap.mem_ker.mpr
    (closes W large read (large_action read add trim h) large_valid)⟩,rfl,rfl⟩

end
end ACSP.Hurwitz.Machine
