import ACSP.HurwitzColumns

/-! # The two finite Weil matrices from the action on six coordinates

Use the splitting in Remark small-ranks-details. The input to the
quaternionic matrices is (a₁,b₃,a₂,b₂,a₃,b₁). The output is
(c₁,e₃,c₂,e₂,c₃,e₁). The formula for a point mass at a runs over
all b and adds η ζ^((ec−ba)/2) at c. Retain the lexicographically
first member of each pair of opposite points.
-/
namespace ACSP.Hurwitz.Formula
open Machine

structure Point where
  x : ℕ
  y : ℕ
  z : ℕ

def grid (p i : ℕ) : Point := ⟨i / (p*p),i / p % p,i % p⟩

def point (p i : ℕ) : Point :=
  if i ≤ p/2 then ⟨0,0,i⟩
  else if i ≤ p*p/2 then
    let j := i - (p/2+1)
    ⟨0,1+j/p,j%p⟩
  else
    let j := i - (p*p/2+1)
    ⟨1+j/(p*p),j/p%p,j%p⟩

def rep (p : ℕ) (c : Point) : Bool :=
  if c.x ≠ 0 then decide (2*c.x < p)
  else if c.y ≠ 0 then decide (2*c.y < p)
  else decide (2*c.z < p)

def index (p : ℕ) (c : Point) : ℕ :=
  if c.x ≠ 0 then p*p/2 + 1 + (c.x-1)*p*p + c.y*p + c.z
  else if c.y ≠ 0 then p/2 + 1 + (c.y-1)*p + c.z
  else c.z

def neg (p : ℕ) (a : Point) : Point := ⟨(p-a.x)%p,(p-a.y)%p,(p-a.z)%p⟩
def dot (a b : Point) := a.x*b.x + a.y*b.y + a.z*b.z

def transform (p : ℕ) (g : Bool) (a b : Point) : Point × Point :=
  let x := a.x
  let y := a.y
  let z := a.z
  let u := b.z
  let v := b.y
  let w := b.x
  if p = 3 then
    if g then
      (⟨z,(y+v+2*z)%3,(x+y+v+2*z+2*w)%3⟩,⟨(u+2*y+z)%3,(2*y+2*w)%3,w⟩)
    else
      (⟨(2*z+w)%3,(2*y+v)%3,(2*x+u)%3⟩,⟨(2*u)%3,(2*y)%3,(2*w)%3⟩)
  else
    if g then
      (⟨z,(2*y+3*v+4*z)%5,(x+2*y+3*v+3*z+2*w)%5⟩,
        ⟨(u+4*y+4*v+z+w)%5,(4*y+4*v+4*w)%5,w⟩)
    else
      (⟨(2*z+2*w)%5,(3*y+v)%5,(2*x+2*u)%5⟩,
        ⟨(x+4*u)%5,(2*y+v)%5,(z+4*w)%5⟩)

def degree (p : ℕ) := if p = 3 then 2 else 4

/-- Multiplication by the polynomial generator. At 3 use the basis
1,t⁵ and the relation (t⁵)²=t⁵+1. At 5 use t⁴=t+1. -/
def times (p x : ℕ) : ℕ :=
  let d := degree p
  ((2*x) % 2^d) ^^^ (if 2*x ≥ 2^d then 3 else 0)

def root (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => times p (root p j)

/-- Multiply the coefficient at binary place j by η ζ^r. -/
def weight (p j r : ℕ) : ℕ :=
  if p = 3 then root p ((1+r+j)%3)
  else root p ((5+3*r+j)%15)

def term (p : ℕ) (g : Bool) (j : ℕ) (a b : Point) : ℕ :=
  let (c,e) := transform p g a b
  if rep p c then
    let r := ((dot e c + p - dot b a % p) * ((p+1)/2)) % p
    weight p j r <<< (degree p * index p c)
  else 0

def mass (p : ℕ) (g : Bool) (j : ℕ) (a : Point) : ℕ :=
  (List.range (p^3)).foldl (fun s i => s ^^^ term p g j a (grid p i)) 0

def column (p : ℕ) (g : Bool) (i : ℕ) : ℕ :=
  let d := degree p
  let j := i%d
  let a := point p (i/d)
  let x := mass p g j a
  if i < d then x else x ^^^ mass p g j (neg p a)

def agrees (p : ℕ) (g : Bool) (i : ℕ) : Bool :=
  let d := data p
  let m := if g then d.b else d.a
  act d.logWidth m (2^i) == column p g i

def testBoth (p j : ℕ) := agrees p false j && agrees p true j

def compareBlock (p i n : ℕ) :=
  (((List.range (count p)).drop i).take n).all (testBoth p)

theorem combine (p i n : ℕ) (h : compareBlock p i n = true)
    (t : ((List.range (count p)).drop (i+n)).all (testBoth p) = true) :
    ((List.range (count p)).drop i).all (testBoth p) = true := by
  rw [← List.drop_drop] at t
  unfold compareBlock at h
  rw [← List.take_append_drop n ((List.range (count p)).drop i), List.all_append,h,t]
  rfl

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem three_formula : (List.range (count 3)).all (testBoth 3) = true := by decide +kernel

private theorem piece0 : compareBlock 5 0 28 = true := by decide +kernel
private theorem piece28 : compareBlock 5 28 28 = true := by decide +kernel
private theorem piece56 : compareBlock 5 56 28 = true := by decide +kernel
private theorem piece84 : compareBlock 5 84 28 = true := by decide +kernel
private theorem piece112 : compareBlock 5 112 28 = true := by decide +kernel
private theorem piece140 : compareBlock 5 140 28 = true := by decide +kernel
private theorem piece168 : compareBlock 5 168 28 = true := by decide +kernel
private theorem piece196 : compareBlock 5 196 28 = true := by decide +kernel
private theorem piece224 : compareBlock 5 224 28 = true := by decide +kernel

theorem five_formula : (List.range (count 5)).all (testBoth 5) = true := by
  change ((List.range (count 5)).drop 0).all (testBoth 5) = true
  refine combine 5 0 28 piece0 ?_
  refine combine 5 28 28 piece28 ?_
  refine combine 5 56 28 piece56 ?_
  refine combine 5 84 28 piece84 ?_
  refine combine 5 112 28 piece112 ?_
  refine combine 5 140 28 piece140 ?_
  refine combine 5 168 28 piece168 ?_
  refine combine 5 196 28 piece196 ?_
  refine combine 5 224 28 piece224 ?_
  rw [List.drop_eq_nil_of_le (by rw [List.length_range]; decide)]
  rfl

theorem column_eq (p : ℕ) (prime : p = 3 ∨ p = 5) (g : Bool) (i : ℕ) (hi : i < count p) :
    act (data p).logWidth (if g then (data p).b else (data p).a) (2^i) = column p g i := by
  have a : (List.range (count p)).all (testBoth p) = true := by
    rcases prime with rfl|rfl
    · exact three_formula
    exact five_formula
  have t := Bool.and_eq_true_iff.mp (List.all_eq_true.mp a i (List.mem_range.mpr hi))
  cases g
  · exact beq_iff_eq.mp t.1
  exact beq_iff_eq.mp t.2

end ACSP.Hurwitz.Formula
