import ACSP.IndexInertia

/-! # A change of polarization by a positive multiple preserves the index -/
namespace ACSP.Inversion.Index
open Polynomial
noncomputable section

theorem positiveRoots_dilate (P : ℝ[X]) {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    positiveRoots (C b * P.comp (C a * X)) = positiveRoots P := by
  have h := P.map_roots_comp_C_mul_X_add_C a 0 (isUnit_iff_ne_zero.mpr ha.ne')
  simp only [map_zero,add_zero] at h
  unfold positiveRoots
  rw [roots_C_mul _ hb,← h,Multiset.filter_map,Multiset.card_map]
  simp only [Function.comp_def,mul_pos_iff_of_pos_left ha]

def quotientPolynomial (P : ℝ[X]) (m d : ℕ) : ℝ[X] :=
  C (d:ℝ)⁻¹ * P.comp (C (m:ℝ) * X)

theorem quotient_index (P : ℝ[X]) {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    positiveRoots (quotientPolynomial P m d) = positiveRoots P :=
  positiveRoots_dilate P (by exact_mod_cast hm) (by positivity)

theorem quotient_eval (P : ℝ[X]) {m d : ℕ} (hd : 0 < d) (t : ℕ) (v : ℤ)
    (eq : P.eval ((m*t : ℕ) : ℝ) = ((d:ℤ) * v : ℤ)) :
    (quotientPolynomial P m d).eval (t : ℝ) = (v:ℝ) := by
  have nz : (d:ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_mul,Int.cast_mul,Int.cast_natCast] at eq
  simp only [quotientPolynomial,eval_mul,eval_C,eval_comp,eval_X,eq,inv_mul_cancel_left₀ nz]

end
end ACSP.Inversion.Index
