import ACSP.CurvePolePolynomial

/-! # The top coefficient detects vanishing at infinity -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {a b : k}

theorem Transfer.sectionData (h : (E k).toAffine.Nonsingular a b)
    (z : Space k n) (pos : 0 < n) :
    ∃ c : k, Transfer h n (read z) c ∧ (c = 0 ↔ vanishes z 0) := by
  let A := z.1.val
  let B := z.2.val
  have deg : (normPoly A B).natDegree ≤ n := degree_le z
  have ax : 0 + 2*A.natDegree ≤ n := by
    by_cases hb : B = 0
    · simp [normPoly,hb,natDegree_pow] at deg
      omega
    rw [norm_degree hb] at deg
    omega
  have bx : B = 0 ∨ 3 + 2*B.natDegree ≤ n := by
    by_cases hb : B = 0
    · exact Or.inl hb
    rw [norm_degree hb] at deg
    omega
  have u : Transfer h 0 (fun _ _ => 1) 1 := Transfer.const h 0 1
  have e := (u.polynomial A (Or.inr ax)).add ((Transfer.y h).polynomial B bx)
  simp only [zero_add,one_mul] at e
  refine ⟨_,e,?_⟩
  change _ ↔ (normPoly A B).natDegree < n
  by_cases hb : B = 0
  · simp only [hb,leadingCoeff_zero,ite_self,add_zero,normPoly,zero_pow (by decide : 2 ≠ 0),
      mul_zero,natDegree_pow]
    split
    · next ht =>
      have ha : A ≠ 0 := by intro hh; rw [hh,natDegree_zero] at ht; omega
      exact iff_of_false (leadingCoeff_ne_zero.mpr ha) (by omega)
    · exact iff_of_true rfl (by omega)
  have le := bx.resolve_left hb
  rw [norm_degree hb]
  split
  · next ht =>
    have ha : A ≠ 0 := by intro hh; rw [hh,natDegree_zero] at ht; omega
    rw [ite_eq_right (by omega),add_zero]
    exact iff_of_false (leadingCoeff_ne_zero.mpr ha) (by omega)
  rw [zero_add]
  split
  · exact iff_of_false (leadingCoeff_ne_zero.mpr hb) (by omega)
  · exact iff_of_true rfl (by omega)

end
end ACSP.Inversion.HamiltonCurve.Pole
