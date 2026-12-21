import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The norm-one condition after reduction

Frobenius permutes the roots x,y of the characteristic polynomial.
If it fixes x, that element is a scalar. Conjugation then fixes it
too, so y=x. Thus in both cases the Q-th power of x is y.
-/
namespace ACSP.OddDivision
open Polynomial
noncomputable section
variable {k l : Type} [Field k] [Fintype k] [Field l]

theorem fixed_scalar (ι : k →+* l) {x : l} (h : x ^ Fintype.card k = x) :
    x ∈ Set.range ι := by
  let p : k[X] := X ^ Fintype.card k - X
  have e : p.roots.card = p.natDegree := by
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card,
      FiniteField.roots_X_pow_card_sub_X]
    exact Finset.card_univ
  have m : x ∈ (p.map ι).roots := by
    apply (mem_roots (map_ne_zero (FiniteField.X_pow_card_sub_X_ne_zero k
      Fintype.one_lt_card))).mpr
    simp [IsRoot.def,h]
  rw [← roots_map_of_injective_of_card_eq_natDegree ι.injective e,Multiset.mem_map] at m
  obtain ⟨a,_,ha⟩ := m
  exact ⟨a,ha⟩

theorem residue_power [CharP k 2] (ι : k →+* l) {f : ℕ} (card : Fintype.card k = 2^f)
    {x y : l} (mul : x*y = 1) (tr : x + y ∈ Set.range ι)
    (central : x ∈ Set.range ι → x = y) : x^(2^f+1) = 1 := by
  obtain ⟨a,ha⟩ := tr
  have : CharP l 2 := CharP.of_ringHom_of_ne_zero ι 2 (by decide)
  have e : x^(2^f) + y^(2^f) = x + y := by
    rw [← add_pow_expChar_pow,← ha,← card,← map_pow,FiniteField.pow_card]
  have m : x^(2^f) * y^(2^f) = x * y := by rw [← mul_pow,mul,one_pow]
  have q : (x^(2^f) - x) * (x^(2^f) - y) = 0 := by
    linear_combination x^(2^f) * e - m
  have xy : x^(2^f) = y := by
    rcases mul_eq_zero.mp q with a|a
    · have h := sub_eq_zero.mp a
      exact h.trans (central (fixed_scalar ι (by rw [card,h])))
    exact sub_eq_zero.mp a
  rw [pow_succ,xy,mul_comm,mul]

end
end ACSP.OddDivision

