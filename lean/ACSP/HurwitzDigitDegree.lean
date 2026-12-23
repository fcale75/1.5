import ACSP.HurwitzDigitField

/-! # Exact degrees two and four

The relation a^d = 1+a rules out fixation by the d-th power.
For d = 4, fixation by the eighth power would also give
a² = 1+a = a⁴, hence fixation by the square.
-/
namespace ACSP.Hurwitz.FiniteModel
open BinaryMinor Polynomial IntermediateField Module
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)

theorem digit_period {d m : ℕ} (hd : d = 2 ∨ d = 4) (poly : a^d = 1+a)
    (pos : 0 < m) (le : m ≤ d) (fix : a^(2^m) = a) : m = d := by
  have ne : a^d ≠ a := by
    rw [poly]
    exact fun h => one_ne_zero (add_right_cancel (h.trans (zero_add a).symm))
  rcases hd with rfl|rfl
  · by_contra e
    rw [show m = 1 by omega] at fix
    exact ne fix
  have small : a^2 ≠ a := by
    intro h
    apply ne
    rw [show 4 = 2*2 by rfl,pow_mul,h,h]
  interval_cases m
  · exact (small fix).elim
  · exact (ne fix).elim
  · have eq : a^2 = 1+a := by
      rw [show (2:ℕ)^3 = 4*2 by rfl,pow_mul,poly,CharTwo.add_sq,one_pow] at fix
      exact Eq.trans (show a^2 = 1+(1+a^2) by rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add])
        (congrArg (fun z => 1+z) fix)
    apply False.elim
    apply ne
    rw [show 4 = 2*2 by rfl,pow_mul,eq,CharTwo.add_sq,one_pow,eq,← add_assoc,
      CharTwo.add_self_eq_zero,zero_add]
  rfl

variable [Algebra F k]

theorem digit_power_basis {d : ℕ} (hd : d = 2 ∨ d = 4) (poly : a^d = 1+a) :
    ∃ u : Basis (Fin d) F F⟮a⟯, ∀ i, algebraMap F⟮a⟯ k (u i) = a^i.val := by
  obtain ⟨ha,le⟩ := digit_integral a (by omega : 1 < d) poly
  exact digit_basis a ha (digit_period a hd poly (minpoly.natDegree_pos ha) le (digit_frobenius a ha))

end
end ACSP.Hurwitz.FiniteModel
