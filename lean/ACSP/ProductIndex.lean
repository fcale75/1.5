import ACSP.TraceIndex

/-!
# Index one for the product and its complementary factor

The argument works on any subset containing the distinguished
negative factor. Use the Euler polynomial of each factor before
pullback by the isogeny.
-/
namespace ACSP.Inversion.Index
open NumberField Matrix Module Polynomial
noncomputable section

variable {J : Type} [DecidableEq J]

theorem product (P : J → Polynomial ℝ) (ne : ∀ j, P j ≠ 0) (s : Finset J) :
    positiveRoots (∏ j ∈ s, P j) = ∑ j ∈ s, positiveRoots (P j) := by
  induction s using Finset.induction_on with
  | empty => simp [positiveRoots]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
    have h : P a * (∏ j ∈ s, P j) ≠ 0 :=
      mul_ne_zero (ne _) (Finset.prod_ne_zero_iff.mpr (fun j _ => ne j))
    simp only [positiveRoots, roots_mul h, Multiset.filter_add, Multiset.card_add]

variable {F I : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I]

theorem product_one (b : Basis I ℚ F) (d : J → F) (j₀ : J) (σ : F →+* ℝ)
    (neg : σ (d j₀) < 0) (pos : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ (d j₀))
    (other : ∀ j, j ≠ j₀ → ∀ τ : F →+* ℝ, 0 < τ (d j))
    (P : J → Polynomial ℝ) (r degree : J → ℝ) (hr : ∀ j, 0 < r j)
    (hd : ∀ j, degree j ≠ 0)
    (rr : ∀ j (n : ℕ), (degree j * (P j).eval (n : ℝ))^2 =
      ((scalar I (n : ℝ) + r j • form b (d j)).det)^2)
    (s : Finset J) (mem : j₀ ∈ s) (Q : Polynomial ℝ)
    (kunneth : ∀ n : ℕ, Q.eval (n : ℝ) = ∏ j ∈ s, (P j).eval (n : ℝ)) :
    positiveRoots Q = 1 := by
  have eq : Q = ∏ j ∈ s, P j := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq, kunneth, eval_prod]
  have ne (j : J) : P j ≠ 0 := euler_ne _ _ (rr j)
  rw [eq, product P ne, Finset.sum_eq_single_of_mem j₀ mem]
  · exact one b neg pos _ (hr j₀) (hd j₀) (rr j₀)
  · intro j _ hj
    exact zero b (other j hj) _ (hr j) (hd j) (rr j)

end
end ACSP.Inversion.Index
