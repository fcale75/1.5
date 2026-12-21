import ACSP.FramePullback

/-! # The addition formula from the see-saw principle

The ring of functions regular at a point on X × X is taken on the
algebraic product. The hypothesis concerns only tensor products of
pullbacks of a fixed line bundle by regular maps.
-/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] {R : LocalFunctions k X}
    {F G H : Frame k X}

def tensorPair (F : Frame k X) (u v : X × X → X) :=
  pullFrame F u * pullFrame F v

structure ProductLaw (R : LocalFunctions k X) where
  prod : LocalFunctions k (X × X)
  fst : prod.RegularMap R Prod.fst
  snd : prod.RegularMap R Prod.snd
  add : prod.RegularMap R (fun t => t.1 + t.2)
  sub : prod.RegularMap R (fun t => t.1 - t.2)
  pair : ∀ {u v : X → X}, R.RegularMap R u → R.RegularMap R v →
    R.RegularMap prod (fun x => (u x,v x))


namespace ProductLaw
variable (L : ProductLaw R)

/-- Tensor products of pullbacks of F. -/
inductive Generated (L : ProductLaw R) (F : Frame k X) : Frame k (X × X) → Prop
  | pull (u : X × X → X) (h : L.prod.RegularMap R u) : Generated L F (pullFrame F u)
  | mul {A B} : Generated L F A → Generated L F B → Generated L F (A * B)

def Seesaw (F : Frame k X) : Prop :=
  ∀ {A B}, L.Generated F A → L.Generated F B →
    (∀ y : X, R.Same (pullFrame A (fun x => (x,y))) (pullFrame B (fun x => (x,y)))) →
    R.Same (pullFrame A (fun y => (0,y))) (pullFrame B (fun y => (0,y))) →
    L.prod.Same A B

include L in
theorem regular_nsmul (n : ℕ) : R.RegularMap R (fun x => n • x) := by
  induction n with
  | zero => simpa only [zero_smul] using regular_const R R 0
  | succ n ih =>
    simp only [add_smul,one_smul]
    exact L.add.comp (L.pair ih (regular_id R))

def sumDiff (F : Frame k X) := tensorPair F (fun t => t.1 + t.2) (fun t => t.1 - t.2)
def externalSquare (F : Frame k X) := (tensorPair F Prod.fst Prod.snd)^2

theorem vertical (y : X)
    (h : R.Same (move F y * move F (-y)) (F*F)) :
    R.Same (pullFrame (sumDiff F) (fun x => (x,y)))
      (pullFrame (externalSquare F) (fun x => (x,y))) := by
  have b := (R.same_mul (same_self R F) (pull_const R F y)).powers 2
  rw [mul_one,pow_two F] at b
  have eq : pullFrame (sumDiff F) (fun x => (x,y)) = move F y * move F (-y) := by
    ext x t
    simp [pullFrame,sumDiff,tensorPair,move,sub_eq_add_neg]
  rw [eq]
  exact h.chain b.reverse

theorem horizontal (h : R.Same (pullFrame F Neg.neg) F) :
    R.Same (pullFrame (sumDiff F) (fun y => (0,y)))
      (pullFrame (externalSquare F) (fun y => (0,y))) := by
  have b := (R.same_mul (pull_const R F 0) (same_self R F)).powers 2
  rw [one_mul,pow_two F] at b
  have eq : pullFrame (sumDiff F) (fun y => (0,y)) = F * pullFrame F Neg.neg := by
    ext x t
    simp [pullFrame,sumDiff,tensorPair]
  rw [eq]
  exact (R.same_mul (same_self R F) h).chain b.reverse

theorem addition (h : L.Seesaw F) (symm : R.Same (pullFrame F Neg.neg) F)
    (opp : ∀ y, R.Same (move F y * move F (-y)) (F*F)) :
    L.prod.Same (sumDiff F) (externalSquare F) := by
  have gen : L.Generated F (tensorPair F Prod.fst Prod.snd) :=
    .mul (.pull _ L.fst) (.pull _ L.snd)
  refine h (.mul (.pull _ L.add) (.pull _ L.sub)) ?_ (fun y => vertical y (opp y)) (horizontal symm)
  unfold externalSquare
  rw [pow_two]
  exact .mul gen gen

end ProductLaw
end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
