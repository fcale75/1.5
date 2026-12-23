import ACSP.DiagramResolution
import ACSP.OperatorNoetherian

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable {M : Finset ι → Submodule k V} {N : Finset ι → Submodule k W}

/-- The action of Laurent monomials on the common ambient space.
Only monomials of degree zero matter on intersections. -/
structure Action (ι k V : Type) [Field k] [AddCommGroup V] [Module k V] where
  move : (ι → ℤ) → Module.End k V
  zero : move 0 = 1
  add : ∀ a b, move (a + b) = move a * move b

def basis (i : ι) : ι → ℤ := Pi.single i 1

def step (i j : ι) := basis j - basis i

namespace Action
variable (t : Action ι k V)

def chart (i j : ι) := t.move (step i j)

omit [DecidableEq ι] in
theorem apply_add (a b : ι → ℤ) (x : V) :
    t.move (a + b) x = t.move a (t.move b x) := by
  rw [t.add]
  rfl

omit [DecidableEq ι] in
theorem apply_zero (x : V) : t.move 0 x = x := by rw [t.zero]; rfl

omit [DecidableEq ι] in
theorem undo (a : ι → ℤ) (x : V) : t.move (-a) (t.move a x) = x := by
  rw [← apply_add,neg_add_cancel,apply_zero]

theorem commute_chart (i j l : ι) : Commute (t.chart i j) (t.chart i l) := by
  change t.move _ * t.move _ = t.move _ * t.move _
  rw [← t.add,← t.add,add_comm]

def Stable (M : Finset ι → Submodule k V) : Prop :=
  ∀ J, ∀ i ∈ J, Operators.invariantSpace (t.chart i) (M J)

def Localizes (M : Finset ι → Submodule k V) : Prop :=
  ∀ J, ∀ i ∈ J, ∀ j, ∀ x ∈ M (insert j J), ∃ n : ℕ, t.move (n • step i j) x ∈ M J

def ChartFinite (M : Finset ι → Submodule k V) : Prop :=
  ∀ i : ι, Operators.generated (t.chart i) (M {i})

structure Coherent (M : Finset ι → Submodule k V) : Prop where
  mono : Monotone M
  stable : t.Stable M
  localizes : t.Localizes M
  finite : t.ChartFinite M

variable {t} in
theorem Stable.iterate (h : t.Stable M) {J : Finset ι} {i : ι} (hi : i ∈ J)
    (j : ι) {x : V} (hx : x ∈ M J) (n : ℕ) : t.move (n • step i j) x ∈ M J := by
  induction n with
  | zero => simpa only [zero_smul,apply_zero] using hx
  | succ n ih =>
    rw [succ_nsmul,add_comm,apply_add]
    exact h J i hi j _ ih

end Action

end Diagram
end
end ACSP.Polarization.Finiteness
