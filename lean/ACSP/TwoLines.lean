import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

/-!
# Trace zero and the two eigenlines

The finite group argument in "The residual representation" in §4 of maincsp.
The chosen basis diagonalizes a collection of elements with distinct eigenvalue
ratios. It can be the image of wild inertia. No classification of subgroups of
GL₂, algebraic closure, or counting of orbits of pairs of lines is needed.
-/

namespace ACSP.TwoLines

open Matrix

variable {G K I : Type*} [Group G] [Field K]
variable (ρ : G →* GL (Fin 2) K)

/-- The elements of trace zero in the given representation. -/
def Z := {g : G // (ρ g).val.trace = 0}

/-- A diagonal matrix preserves each axis. -/
def fixes (g : G) : Prop := (ρ g).val 0 1 = 0 ∧ (ρ g).val 1 0 = 0

/-- An antidiagonal matrix exchanges the two axes. -/
def swaps (g : G) : Prop := (ρ g).val 0 0 = 0 ∧ (ρ g).val 1 1 = 0

/-- A family of diagonal elements, distinct even in the projective group. -/
structure Family (I : Type*) where
  t : I → G
  diag : ∀ i, fixes ρ (t i)
  sep : ∀ i j, (ρ (t i)).val 0 0 * (ρ (t j)).val 1 1 =
    (ρ (t j)).val 0 0 * (ρ (t i)).val 1 1 → i = j

variable {ρ}

private lemma entries (g h : G) (i j : Fin 2) :
    (ρ (g * h)).val i j =
      (ρ g).val i 0 * (ρ h).val 0 j + (ρ g).val i 1 * (ρ h).val 1 j := by
  simp only [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_ne (g : G) :
    (ρ g).val 0 0 * (ρ g).val 1 1 ≠ (ρ g).val 0 1 * (ρ g).val 1 0 := by
  simpa only [Matrix.det_fin_two, sub_ne_zero] using
    Matrix.GeneralLinearGroup.det_ne_zero (ρ g)

private lemma offdiag_ne {g : G} (hg : swaps ρ g) :
    (ρ g).val 0 1 ≠ 0 ∧ (ρ g).val 1 0 ≠ 0 := by
  have h := det_ne (ρ := ρ) g
  rw [hg.1, zero_mul] at h
  exact ⟨left_ne_zero_of_mul h.symm, right_ne_zero_of_mul h.symm⟩

variable (D : Family ρ I)

/-- Comparing two nonzero entries determines which diagonal element was used. -/
private lemma determine (i j : I) {u v : K} (hu : u ≠ 0)
    (h₀ : (ρ (D.t i)).val 0 0 * u = (ρ (D.t j)).val 0 0 * v)
    (h₁ : (ρ (D.t i)).val 1 1 * u = (ρ (D.t j)).val 1 1 * v) : i = j := by
  apply D.sep
  apply mul_right_cancel₀ hu
  rw [mul_right_comm _ _ u, h₀, mul_assoc, mul_comm v, ← h₁, mul_assoc]

private lemma rows {i j : I} {x y : G} (eq : D.t i * x = D.t j * y) (a b : Fin 2) :
    (ρ (D.t i)).val 0 0 * (ρ x).val 0 a = (ρ (D.t j)).val 0 0 * (ρ y).val 0 a ∧
    (ρ (D.t i)).val 1 1 * (ρ x).val 1 b = (ρ (D.t j)).val 1 1 * (ρ y).val 1 b := by
  have h₀ := congrArg (fun g => (ρ g).val 0 a) eq
  have h₁ := congrArg (fun g => (ρ g).val 1 b) eq
  simpa only [entries, (D.diag i).1, (D.diag i).2, (D.diag j).1, (D.diag j).2,
    zero_mul, add_zero, zero_add] using And.intro h₀ h₁

variable [CharP K 2]

private lemma regular {i j : I} {x y : Z ρ} (hx : ¬ swaps ρ x.val)
    (eq : D.t i * x.val = D.t j * y.val) : i = j := by
  have diagEq (z : Z ρ) : (ρ z.val).val 0 0 = (ρ z.val).val 1 1 := by
    simpa only [Matrix.trace_fin_two, CharTwo.add_eq_zero] using z.property
  obtain ⟨a,b⟩ := rows D eq 0 1
  rw [← diagEq x, ← diagEq y] at b
  exact determine D i j (fun h => hx ⟨h, (diagEq x).symm.trans h⟩) a b

omit [CharP K 2] in
/-- If h moves a coordinate line off the axes, one column of h has no zero
entries. The opposite column of h*x for x antidiagonal is a nonzero multiple
of this column. -/
private lemma exchanged {i j : I} {h x y : G} (hx : swaps ρ x) (hy : swaps ρ y)
    (hh : ¬ (fixes ρ h ∨ swaps ρ h)) (eq : D.t i * (h * x) = D.t j * (h * y)) :
    i = j := by
  have mixed : ((ρ h).val 0 0 ≠ 0 ∧ (ρ h).val 1 0 ≠ 0) ∨
      ((ρ h).val 0 1 ≠ 0 ∧ (ρ h).val 1 1 ≠ 0) := by
    have hd := det_ne (ρ := ρ) h
    by_cases h₀ : (ρ h).val 0 0 = 0
    · right
      exact ⟨fun e => hd (by rw [h₀, e, zero_mul, zero_mul]), fun e => hh (.inr ⟨h₀,e⟩)⟩
    by_cases h₁ : (ρ h).val 1 0 = 0
    · right
      exact ⟨fun e => hh (.inl ⟨e,h₁⟩), fun e => hd (by rw [h₁,e,mul_zero,mul_zero])⟩
    exact .inl ⟨h₀,h₁⟩
  rcases mixed with ⟨a,b⟩ | ⟨a,b⟩
  · obtain ⟨u,v⟩ := rows D eq 1 1
    simp only [entries, hx.2, hy.2, mul_zero, add_zero, mul_left_comm _ ((ρ h).val _ 0)] at u v
    exact determine D i j (offdiag_ne hx).1 (mul_left_cancel₀ a u) (mul_left_cancel₀ b v)
  · obtain ⟨u,v⟩ := rows D eq 0 0
    simp only [entries, hx.1, hy.1, mul_zero, zero_add, mul_left_comm _ ((ρ h).val _ 1)] at u v
    exact determine D i j (offdiag_ne hx).2 (mul_left_cancel₀ a u) (mul_left_cancel₀ b v)

variable [Finite G]

include D

/-- A single injection gives the estimate. Use t*x on the first part of Z
and t*h*x on the second part. -/
theorem trace_bound {h : G} (hh : ¬ (fixes ρ h ∨ swaps ρ h)) :
    Nat.card I * Nat.card (Z ρ) ≤ 2 * Nat.card G := by
  classical
  let f : I × Z ρ → Bool × G := fun ⟨i,x⟩ =>
    if swaps ρ x.val then (true, D.t i * (h * x.val)) else (false, D.t i * x.val)
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    change (if swaps ρ x.val then _ else _) = (if swaps ρ y.val then _ else _) at eq
    split_ifs at eq with hx hy hy
    · have e := congrArg Prod.snd eq
      have ij := exchanged D hx hy hh e
      subst j
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel (mul_left_cancel e)))
    · cases eq
    · cases eq
    · have e := congrArg Prod.snd eq
      have ij := regular D hx e
      subst j
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    using Nat.card_le_card_of_injective f inj

/-- If the trace-zero proportion exceeds 2/d for d distinct diagonal ratios,
the two lines are preserved as a pair and some element exchanges them. -/
theorem two_lines (many : 2 * Nat.card G < Nat.card I * Nat.card (Z ρ)) :
    (∀ g : G, fixes ρ g ∨ swaps ρ g) ∧ ∃ g : G, swaps ρ g := by
  constructor
  · intro g
    by_contra bad
    exact (not_le.mpr many) (trace_bound D bad)
  · by_contra none
    let f : I × Z ρ → G := fun ⟨i,x⟩ => D.t i * x.val
    have inj : Function.Injective f := by
      rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have ij := regular D (x := x) (y := y) (i := i) (j := j)
        (fun hx => none ⟨_,hx⟩) eq
      subst j
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
    have small := Nat.card_le_card_of_injective f inj
    rw [Nat.card_prod] at small
    omega

omit D
/-- The explicit diagonal matrices arising at the auxiliary prime have
distinct projective images in characteristic two. -/
def ofDetOne (t : I → G) (diag : ∀ i, fixes ρ (t i))
    (det : ∀ i, (ρ (t i)).val.det = 1)
    (distinct : Function.Injective (fun i => (ρ (t i)).val 0 0)) : Family ρ I where
  t := t
  diag := diag
  sep := by
    intro i j h
    have prod (n : I) : (ρ (t n)).val 0 0 * (ρ (t n)).val 1 1 = 1 := by
      simpa only [Matrix.det_fin_two, (diag n).1, zero_mul, sub_zero] using det n
    apply distinct
    apply frobenius_inj K 2
    simp only [frobenius_def, pow_two]
    calc
      _ = (ρ (t i)).val 0 0 * (ρ (t j)).val 1 1 *
          ((ρ (t i)).val 0 0 * (ρ (t j)).val 0 0) := by
        rw [← one_mul ((ρ (t i)).val 0 0 * (ρ (t i)).val 0 0), ← prod j]
        ring
      _ = _ := by
        rw [h, ← one_mul ((ρ (t j)).val 0 0 * (ρ (t j)).val 0 0), ← prod i]
        ring

omit [Finite G] [CharP K 2] in
private lemma incompatible {g : G} (h : swaps ρ g) : ¬ fixes ρ g :=
  fun f => (offdiag_ne h).1 f.1

omit [Finite G] [CharP K 2] in
/-- The permutation of the two lines, with 1 in Z/2 indicating interchange. -/
theorem sign_of_pair (pair : ∀ g : G, fixes ρ g ∨ swaps ρ g) (someSwap : ∃ g, swaps ρ g) :
    ∃ ε : G →* Multiplicative (ZMod 2), Function.Surjective ε ∧
      ∀ g, ε g = 1 ↔ fixes ρ g := by
  classical
  let flag (g : G) : ZMod 2 := if fixes ρ g then 0 else 1
  have f0 {g : G} (h : fixes ρ g) : flag g = 0 := by simp [flag, h]
  have f1 {g : G} (h : swaps ρ g) : flag g = 1 := by simp [flag, incompatible h]
  have neutral : fixes ρ 1 := by simp [fixes]
  have add (x y : G) : flag (x * y) = flag x + flag y := by
    rcases pair x with a|a <;> rcases pair y with b|b
    · rw [f0 a, f0 b, add_zero]
      apply f0
      simp only [fixes, entries, mul_zero, zero_mul, add_zero, and_self, a.1, a.2, b.1, b.2]
    · rw [f0 a, f1 b, zero_add]
      apply f1
      simp only [swaps, entries, mul_zero, zero_mul, add_zero, and_self, a.1, a.2, b.1, b.2]
    · rw [f1 a, f0 b, add_zero]
      apply f1
      simp only [swaps, entries, mul_zero, zero_mul, add_zero, and_self, a.1, a.2, b.1, b.2]
    · rw [f1 a, f1 b, CharTwo.add_self_eq_zero]
      apply f0
      simp only [fixes, entries, mul_zero, zero_mul, add_zero, and_self, a.1, a.2, b.1, b.2]
  let ε : G →* Multiplicative (ZMod 2) :=
    { toFun := fun g => Multiplicative.ofAdd (flag g)
      map_one' := by rw [f0 neutral, ofAdd_zero]
      map_mul' := fun g h => by rw [add, ofAdd_add] }
  refine ⟨ε, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := someSwap
    rw [Function.Surjective, Multiplicative.forall]
    intro z
    have cases2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases cases2 z with rfl|rfl
    · exact ⟨1, congrArg Multiplicative.ofAdd (f0 neutral)⟩
    · exact ⟨w, congrArg Multiplicative.ofAdd (f1 hw)⟩
  · intro g
    change Multiplicative.ofAdd (flag g) = Multiplicative.ofAdd 0 ↔ _
    simp [flag]

include D in
/-- The finite quotient that cuts out the quadratic extension. -/
theorem quadratic_character (many : 2 * Nat.card G < Nat.card I * Nat.card (Z ρ)) :
    ∃ ε : G →* Multiplicative (ZMod 2), Function.Surjective ε ∧
      (∀ g, ε g = 1 ↔ fixes ρ g) ∧ (∀ g, ε g ≠ 1 ↔ swaps ρ g) := by
  obtain ⟨pair, sw⟩ := two_lines D many
  obtain ⟨ε, onto, ker⟩ := sign_of_pair pair sw
  refine ⟨ε, onto, ker, ?_⟩
  intro g
  rw [Ne, ker]
  exact ⟨fun hn => (pair g).resolve_left hn, incompatible⟩

omit [Finite G] [CharP K 2] in
/-- For a split auxiliary place it suffices to centralize one element with
distinct diagonal entries. -/
theorem fixes_of_commute {g w : G} (hw : fixes ρ w)
    (reg : (ρ w).val 0 0 ≠ (ρ w).val 1 1)
    (comm : Commute (ρ g) (ρ w)) : fixes ρ g := by
  have eq : ρ (g*w) = ρ (w*g) := by rw [map_mul, map_mul]; exact comm.eq
  have eq' (a b : Fin 2) := congrArg (fun M : GL (Fin 2) K => M.val a b) eq
  have u := eq' 0 1
  have v := eq' 1 0
  simp only [entries, hw.1, hw.2, zero_mul, mul_zero, add_zero, zero_add] at u v
  constructor
  · by_contra h
    rw [mul_comm _ ((ρ w).val 1 1)] at u
    exact reg (mul_right_cancel₀ h u.symm)
  · by_contra h
    rw [mul_comm _ ((ρ w).val 0 0)] at v
    exact reg (mul_right_cancel₀ h v)

end ACSP.TwoLines


