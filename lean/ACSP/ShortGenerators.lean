import ACSP.ShortSpan
import ACSP.IntegralGram

/-! # A criterion for finite generation of the integral isometry group

Use a connected family of real coordinates. Assume that the nonzero
lattice vectors are uniformly separated from zero, the determinant
is bounded in absolute value, and the pairings of vectors of bounded
length take only finitely many values throughout the family.
-/
namespace ACSP.Arithmetic.ShortCover
open SmallVector Module Set
variable {I A X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [AddCommGroup A]
    [TopologicalSpace X] [ConnectedSpace X] (B : (I → ℤ) →ₗ[ℤ] (I → ℤ) →ₗ[ℤ] A)
    (reg : Function.Injective B) (f : X → (I → ℝ) →ₗ[ℝ] (I → ℝ))

include reg in
theorem finite_generation {δ D : ℝ} (pos : 0 < δ) (vol : 0 < D)
    (det : ∀ x, (f x).det ≠ 0) (bound : ∀ x, |(f x).det| ≤ D)
    (low : ∀ x z, z ≠ 0 → ∃ i, δ ≤ |integralMap (f x) z i|)
    (op : ∀ z i, Continuous (fun x => integralMap (f x) z i))
    (stable : ∀ (g : isometries B) x, ∃ y, ∀ z, integralMap (f y) (g.val z) = integralMap (f x) z)
    (fin : ∀ C : ℝ, 0 < C → ∃ s : Set A, s.Finite ∧
      ∀ x v w, (∀ i, |integralMap (f x) v i| < C) → (∀ i, |integralMap (f x) w i| < C) →
        B v w ∈ s) : Group.FG (isometries B) := by
  obtain ⟨C,m,pc,pm,tuple⟩ := bounded_tuple (I := I) pos vol
  have : NeZero m := ⟨pm.ne'⟩
  let T := I → ZMod m
  let U : tuples (I → ℤ) T → Set X := fun v => {x | ∀ j i, |integralMap (f x) (v.val j) i| < C}
  apply gram_finite B reg U
  · intro v
    unfold U
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_iInter_of_finite
      (fun i => isOpen_lt (op (v.val j) i).abs continuous_const))
  · intro x
    obtain ⟨u,span,h⟩ := tuple (f x) (det x) (bound x) (low x)
    exact ⟨⟨u,span⟩,h⟩
  · rintro g v ⟨x,hx⟩
    obtain ⟨y,hy⟩ := stable g x
    refine ⟨y,fun j i => ?_⟩
    change |integralMap (f y) (g.val (v.val j)) i| < C
    rw [hy]
    exact hx j i
  obtain ⟨s,fs,h⟩ := fin C pc
  refine ⟨s,fs,?_⟩
  rintro p ⟨x,h₁,h₂⟩ i j
  have b (a : T ⊕ T) : ∀ t, |integralMap (f x) (both p a) t| < C := by
    cases a with
    | inl u => exact h₁ u
    | inr v => exact h₂ v
  exact h x _ _ (b i) (b j)

end ACSP.Arithmetic.ShortCover
