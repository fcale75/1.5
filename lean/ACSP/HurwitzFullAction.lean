import ACSP.HurwitzSimpleVanishing

/-! # The even functions and the subspace vanishing at zero

Reading an integer after shifting by the coefficient degree inserts
a zero at the origin. The action on these vectors is precisely the
action used in the computation on the simple module.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

open Module
noncomputable section

variable {n : ℕ} {V : Rep.{0} F H} (b : Basis (Fin n) F V)

def FullFormula (p : ℕ) : Prop :=
  ∀ g : Bool, ∀ i : Fin n, V.ρ (if g then B else A) (b i) =
    readBits b (Formula.column p g i.val)

theorem full_action (p : ℕ) (hp : p = 3 ∨ p = 5) (size : count p = n)
    (formula : FullFormula b p) : Action V (data p) (readBits b) := by
  have ck : checks (data p) (count p) = true := by
    rcases hp with rfl|rfl
    · exact three_checks
    exact five_checks
  rw [size] at ck
  apply of_columns V _ _ _ _ ck
  refine ⟨read_add b,read_trim b,?_,?_⟩
  · intro i hi
    have e := Formula.column_eq p hp false i (by omega)
    change act (data p).logWidth (data p).a (2^i) = _ at e
    rw [e,read_power b ⟨i,hi⟩]
    exact (formula false ⟨i,hi⟩).symm
  intro i hi
  have e := Formula.column_eq p hp true i (by omega)
  change act (data p).logWidth (data p).b (2^i) = _ at e
  rw [e,read_power b ⟨i,hi⟩]
  exact (formula true ⟨i,hi⟩).symm

def awayBits (r x : ℕ) : V := readBits b (x <<< r)

theorem away_index (r x i : ℕ) (hi : i+r < n) :
    b.repr (awayBits b r x) ⟨i+r,hi⟩ = if x.testBit i then 1 else 0 := by
  simp [awayBits,read_index,bits,Nat.testBit_shiftLeft]

theorem away_power (r i : ℕ) (hi : i+r < n) :
    awayBits b r (2^i) = b ⟨i+r,hi⟩ := by
  rw [awayBits,Nat.shiftLeft_eq,← pow_add]
  exact read_power b ⟨_,hi⟩

theorem away_trim (r d : ℕ) (sz : d+r = n) (x : ℕ) :
    awayBits b r (x &&& (2^d-1)) = awayBits b r x := by
  apply b.repr.injective
  ext i
  rw [awayBits,awayBits,read_index,read_index]
  by_cases he : r ≤ i.val
  · simp [bits,Nat.testBit_shiftLeft,he,show i.val-r < d by omega]
  simp [bits,Nat.testBit_shiftLeft,he]

theorem away_action (p : ℕ) (hp : p = 3 ∨ p = 5) (size : count p = n)
    (h : Action V (data p) (readBits b)) :
    Action V (simpleData p) (awayBits b (Formula.degree p)) := by
  obtain ⟨ck,eq⟩ := simple_checks p hp
  have sz : width p + Formula.degree p = n := by
    rw [← size]
    rcases hp with rfl|rfl <;> rfl
  have col (i : ℕ) (hi : i < width p) (g : Bool) :
      awayBits b (Formula.degree p) (forwardColumn (simpleData p) g i) =
        V.ρ (if g then B else A) (awayBits b (Formula.degree p) (2^i)) := by
    have e := List.all_eq_true.mp eq i (List.mem_range.mpr hi)
    rw [decide_eq_true_eq] at e
    rw [awayBits,e g,awayBits,Nat.shiftLeft_eq,← pow_add]
    cases g
    · exact h.a _
    exact h.b _
  apply of_columns V _ _ _ _ ck
  refine ⟨?_,away_trim b _ _ sz,fun i hi => col i hi false,fun i hi => col i hi true⟩
  intro x y
  unfold awayBits
  rw [← read_add]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : Formula.degree p ≤ i <;> simp [Nat.testBit_shiftLeft,e]

end
end ACSP.Hurwitz.Machine
