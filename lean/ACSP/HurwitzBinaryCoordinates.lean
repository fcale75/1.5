import ACSP.HurwitzAffineColumns

/-!
# Binary coordinates in the simple module

For a binary basis the point-mass formula gives every forward
column. By linearity and the inverse checks this determines the
action of every letter on every vector.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

open Module
noncomputable section

variable {n : ℕ} {V : Rep.{0} F H} (b : Basis (Fin n) F V)

def readBits (x : ℕ) : V := b.equivFun.symm (bits n x)

theorem read_index (x : ℕ) (i : Fin n) :
    b.repr (readBits b x) i = bits n x i := by
  exact congrFun (b.equivFun.apply_symm_apply (bits n x)) i

theorem read_power (i : Fin n) : readBits b (2^i.val) = b i := by
  apply b.repr.injective
  ext j
  rw [read_index,Basis.repr_self,Finsupp.single_apply]
  simp [bits,Nat.testBit_two_pow,Fin.ext_iff]

theorem read_add (x y : ℕ) : readBits b (x ^^^ y) = readBits b x + readBits b y := by
  rw [readBits,xor_bits,map_add]; rfl

theorem read_trim (x : ℕ) : readBits b (x &&& (2^n-1)) = readBits b x := by
  apply b.repr.injective
  ext i
  rw [read_index,read_index]
  simp [bits,i.isLt]

def SimpleFormula (p : ℕ) : Prop :=
  ∀ g : Bool, ∀ i : Fin n, V.ρ (if g then B else A) (b i) =
    readBits b (simpleColumn p g i.val)

theorem simple_action (p : ℕ) (hp : p = 3 ∨ p = 5) (size : width p = n)
    (formula : SimpleFormula b p) : Action V (simpleData p) (readBits b) := by
  have ck := (simple_checks p hp).1
  rw [size] at ck
  apply of_columns V _ _ _ _ ck
  refine ⟨read_add b,read_trim b,?_,?_⟩
  · intro i hi
    change readBits b (forwardColumn (simpleData p) false i) = _
    rw [simple_column_eq p hp false _ (by omega),read_power b ⟨i,hi⟩]
    exact (formula false ⟨i,hi⟩).symm
  intro i hi
  change readBits b (forwardColumn (simpleData p) true i) = _
  rw [simple_column_eq p hp true _ (by omega),read_power b ⟨i,hi⟩]
  exact (formula true ⟨i,hi⟩).symm

theorem read_input (j : Fin (2*n)) :
    readBits b ∘ input n j.val =
      Pi.single (column j).1 (b (column j).2) := by
  have z : readBits b 0 = 0 := linear_zero V _ (read_add b)
  funext g
  by_cases h : j.val < n
  · have e := read_power b ⟨j.val,h⟩
    cases g <;> simp [column,input,h,z,e]
  have e := read_power b ⟨j.val-n,by omega⟩
  cases g <;> simp [column,input,h,z,e]

theorem read_entry (d : Data) (h : Action V d (readBits b)) (j : Fin (2*n))
    (r : Row) (s : Fin n) :
    matrix V b ⟨r,s⟩ (column j) =
      bits n (runWord d (input n j.val false) (input n j.val true) r.val) s := by
  rw [← read_index,run_word V _ _ h (input n j.val) r,read_input]
  exact matrix_entry V b r s (column j).1 (column j).2

theorem matching (d : Data) (h : Action V d (readBits b)) (rows : List (ℕ × ℕ))
    (test : testRows d n rows = true) : matchesRows V b rows := by
  rw [testRows,Bool.and_eq_true] at test
  intro p hp
  have lo := List.all_eq_true.mp test.1 p hp
  rw [decide_eq_true_eq] at lo
  refine ⟨lo.1,lo.2,?_⟩
  intro j
  have e := List.all_eq_true.mp (List.all_eq_true.mp test.2 j.val (List.mem_range.mpr j.isLt)) p hp
  rw [beq_iff_eq] at e
  rw [read_entry b d h]
  simp only [bits,e]

end
end ACSP.Hurwitz.Machine
