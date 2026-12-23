import ACSP.HurwitzLower
import ACSP.HurwitzMinorThree
import ACSP.HurwitzMinorFive

/-!
# Binary matrices on the simple submodule

Omit the point mass at zero. The remaining matrices act on 26 and
248 binary coordinates. Check the forward columns, including the
vanishing of the discarded output, and verify both inverses.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

def width (p : ℕ) := count p - Formula.degree p

def omitOrigin (p m : ℕ) : ℕ :=
  let w := 2^(data p).logWidth
  (m >>> (Formula.degree p * (w+2))) &&& (stripe (w+1) w * (2^width p - 1))

def simpleData (p : ℕ) : Data :=
  let d := data p
  ⟨d.logWidth,0,omitOrigin p d.a,omitOrigin p d.ai,omitOrigin p d.b,omitOrigin p d.bi⟩

def forwardColumn (d : Data) (g : Bool) (i : ℕ) :=
  act d.logWidth (if g then d.b else d.a) (2^i)

def agreesSimple (p : ℕ) : Bool :=
  (List.range (width p)).all fun i =>
    decide (∀ g : Bool,
      forwardColumn (simpleData p) g i <<< Formula.degree p =
        forwardColumn (data p) g (i+Formula.degree p))

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem simple_checks (p : ℕ) (h : p = 3 ∨ p = 5) :
    checks (simpleData p) (width p) = true ∧ agreesSimple p = true := by
  rcases h with rfl | rfl <;> decide +kernel

def simpleColumn (p : ℕ) (g : Bool) (i : ℕ) :=
  Formula.column p g (i+Formula.degree p) >>> Formula.degree p

theorem simple_column_eq (p : ℕ) (h : p = 3 ∨ p = 5) (g : Bool) (i : ℕ) (hi : i < width p) :
    forwardColumn (simpleData p) g i = simpleColumn p g i := by
  have e := List.all_eq_true.mp (simple_checks p h).2 i (List.mem_range.mpr hi)
  rw [decide_eq_true_eq] at e
  have k : i + Formula.degree p < count p := by unfold width at hi; omega
  rw [simpleColumn,← Formula.column_eq p h g _ k,← show
    forwardColumn (simpleData p) g i <<< Formula.degree p =
      act (data p).logWidth (if g then (data p).b else (data p).a) (2^(i+Formula.degree p))
    from e g]
  simp

end ACSP.Hurwitz.Machine
