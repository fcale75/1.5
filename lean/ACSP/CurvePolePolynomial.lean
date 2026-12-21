import ACSP.CurvePoleVariables

/-! # Substitution into a polynomial with a prescribed degree bound -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {a b : k} {h : (E k).toAffine.Nonsingular a b}
    {f g : k → k → k} {c d : k} {m : ℕ}

theorem Transfer.sum {ι : Type} (s : Finset ι) (f : ι → k → k → k) (c : ι → k)
    (u : ∀ i ∈ s, Transfer h n (f i) (c i)) :
    Transfer h n (fun x y => ∑ i ∈ s, f i x y) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Transfer.const h n 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (u i (Finset.mem_insert_self _ _)).add (ih (fun j hj => u j (Finset.mem_insert_of_mem hj)))

theorem Transfer.term (u : Transfer h m f 1) (i : ℕ) (v : m + 2*i ≤ n) (c : k) :
    Transfer h n (fun x y => f x y * (c * x^i)) (if m + 2*i = n then c else 0) := by
  have e := u.mul ((Transfer.const h (n - (m+2*i)) c).mul ((Transfer.x h).pow i))
  simp only [show m + (n - (m+2*i) + 2*i) = n by omega,
    show n - (m+2*i) = 0 ↔ m + 2*i = n by omega,one_pow,mul_one,one_mul] at e
  exact e

theorem Transfer.polynomial (u : Transfer h m f 1) (A : k[X])
    (v : A = 0 ∨ m + 2*A.natDegree ≤ n) :
    Transfer h n (fun x y => f x y * A.eval x)
      (if m + 2*A.natDegree = n then A.leadingCoeff else 0) := by
  rcases v with rfl|v
  · simpa using Transfer.const h n 0
  let S := Finset.range (A.natDegree + 1)
  let c := fun i => if m + 2*i = n then A.coeff i else 0
  have e := Transfer.sum (h := h) (n := n) S
    (fun i x y => f x y * (A.coeff i * x^i)) c
    (fun i hi => u.term i (by unfold S at hi; rw [Finset.mem_range] at hi; omega) _)
  have top : ∑ i ∈ S, c i = c A.natDegree := by
    apply Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _))
    intro i hi ne
    rw [Finset.mem_range] at hi
    exact ite_eq_right (by omega)
  rw [top] at e
  simp only [← Finset.mul_sum,S,← eval_eq_sum_range] at e
  exact e

end
end ACSP.Inversion.HamiltonCurve.Pole
