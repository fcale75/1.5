import ACSP.HurwitzMachine

/-! # Packed matrices for the Weil action

Use w = 2^l bits, padding with zero coordinates. A matrix is stored
row by row with one blank bit after each row. The first multiplication
copies the input into each row. After intersection with the matrix,
folding by xor computes the parity of each row in its lowest bit.
The last multiplication collects these bits into one word.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation

def stripe (s w : ℕ) := (2^(w*s)-1) / (2^s-1)

def parity : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => parity n (x ^^^ (x >>> (2^n : ℕ)))

def act (l m x : ℕ) : ℕ :=
  let w := (2^l : ℕ)
  let a := stripe w w
  let b := stripe (w+1) w
  let mask := 2^w - 1
  let z := parity l (((x &&& mask)*b) &&& m) &&& b
  ((z*a) >>> (w*(w-1))) &&& mask

structure Data where
  logWidth : ℕ
  shift : ℕ
  a : ℕ
  ai : ℕ
  b : ℕ
  bi : ℕ

def Data.left (d : Data) : Pair := ⟨act d.logWidth d.a,act d.logWidth d.ai⟩
def Data.right (d : Data) : Pair :=
  ⟨fun x => act d.logWidth d.b x ^^^ d.shift,
   fun x => act d.logWidth d.bi (x ^^^ d.shift)⟩

def Data.valid (d : Data) := passes d.left d.right

def block (d : Data) (i count : ℕ) : Bool :=
  (((relations d.left d.right).drop i).take count).all (fun q => q.f 0 == 0)

theorem blocks (d : Data) (i count : ℕ) (h : block d i count = true)
    (rest : ((relations d.left d.right).drop (i+count)).all (fun q => q.f 0 == 0) = true) :
    ((relations d.left d.right).drop i).all (fun q => q.f 0 == 0) = true := by
  rw [← List.drop_drop] at rest
  unfold block at h
  rw [← List.take_append_drop count ((relations d.left d.right).drop i),List.all_append,h,rest]
  rfl

noncomputable section
variable {k : Type} [Field k] [CharP k 2] (V : Rep.{0} k H)
    (d : Data) (read : ℕ → V)

structure Action : Prop where
  zero : read 0 = 0
  add : ∀ x y, read (x ^^^ y) = read x + read y
  a : ∀ x, read (act d.logWidth d.a x) = V.ρ A (read x)
  ai : ∀ x, read (act d.logWidth d.ai x) = V.ρ A⁻¹ (read x)
  b : ∀ x, read (act d.logWidth d.b x) = V.ρ B (read x)
  bi : ∀ x, read (act d.logWidth d.bi x) = V.ρ B⁻¹ (read x)

def assignment : Gen → V := fun i => if i then read d.shift else 0

theorem closes (h : Action V d read) (valid : d.valid = true) :
    stack V (assignment V d read) = 0 := by
  let x := assignment V d read
  let u : Model read := {
    perm := asPerm V (letters V x false)
    code := d.left
    forward := fun i => by
      change read (act d.logWidth d.a i) = V.ρ A (read i) + 0
      rw [h.a,add_zero]
    reverse := fun i => by
      change read (act d.logWidth d.ai i) = V.ρ A⁻¹ (read i - 0)
      rw [h.ai,sub_zero] }
  let v : Model read := {
    perm := asPerm V (letters V x true)
    code := d.right
    forward := fun i => by
      change read (act d.logWidth d.b i ^^^ d.shift) = V.ρ B (read i) + read d.shift
      rw [h.add,h.b]
    reverse := fun i => by
      change read (act d.logWidth d.bi (i ^^^ d.shift)) = V.ρ B⁻¹ (read i - read d.shift)
      rw [h.bi,h.add,sub_eq_add_neg,← neg_one_smul k (read d.shift),CharTwo.neg_eq,one_smul] }
  exact solution V read h.zero x (fun i => if i then v else u) (by intro i; cases i <;> rfl) valid

end
end ACSP.Hurwitz.Machine
