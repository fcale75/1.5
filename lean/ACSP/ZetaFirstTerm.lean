import ACSP.KirillovLevel

/-! # Dividing by an Euler factor does not change the first nonzero term -/
namespace ACSP.ClassSet.Kirillov
noncomputable section

def vanishesBelow (f : ℤ → ℂ) (n : ℤ) : Prop := ∀ i, i < n → f i = 0

/-- Multiplication of a Laurent series by an inverse Euler polynomial
with constant coefficient one. The sum runs over its positive degrees. -/
def normalized (P : Polynomial ℂ) (f : ℤ → ℂ) (i : ℤ) : ℂ :=
  f i + ∑ j ∈ Finset.range P.natDegree, P.coeff (j+1) * f (i-(j:ℤ)-1)

theorem normalize_at (P : Polynomial ℂ) {f : ℤ → ℂ} {n : ℤ}
    (h : vanishesBelow f n) : normalized P f n = f n := by
  unfold normalized
  have z : ∀ j ∈ Finset.range P.natDegree, P.coeff (j+1) * f (n-(j:ℤ)-1) = 0 :=
    fun j _ => by rw [h _ (by omega),mul_zero]
  rw [Finset.sum_eq_zero z,add_zero]

theorem normalized_iff (P : Polynomial ℂ) {f : ℤ → ℂ}
    (bound : ∃ m, vanishesBelow f m) (n : ℤ) :
    vanishesBelow (normalized P f) n ↔ vanishesBelow f n := by
  constructor
  · intro vanish
    obtain ⟨m,hm⟩ := bound
    have step (b : ℕ) (le : m+b ≤ n) : vanishesBelow f (m+b) := by
      induction b with
      | zero => simpa using hm
      | succ b ih =>
        have z := ih (by omega)
        intro i hi
        rcases lt_or_eq_of_le (show i ≤ m+b by omega) with lt|rfl
        · exact z i lt
        rw [← normalize_at P z]
        exact vanish _ (by omega)
    intro i hi
    by_cases im : i < m
    · exact hm i im
    exact step (n-m).toNat (by omega) i (by omega)
  intro vanish i hi
  have prev : vanishesBelow f i := fun j hj => vanish j (hj.trans hi)
  rw [normalize_at P prev,vanish i hi]

end
end ACSP.ClassSet.Kirillov
