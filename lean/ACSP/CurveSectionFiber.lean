import ACSP.CurvePoleOrder

/-! # Counting the zeros above one value of x

If both points above x are zeros, x is a common root of the two
coefficients. It then occurs at least twice in the norm polynomial.
-/
namespace ACSP.Inversion.HamiltonCurve.Pole
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

def vanishes (z : Space k n) : Points k → Prop
  | .zero => (poly z).natDegree < n
  | .some x y _ => z.1.val.eval x + y * z.2.val.eval x = 0

omit [CharP k 2] in
theorem scale (z : Space k n) {c : k} (hc : c ≠ 0) (P : Points k) :
    vanishes (c • z) P ↔ vanishes z P := by
  cases P with
  | zero => rw [vanishes,vanishes,scale_degree z hc]
  | some x y h =>
    change (c • z.1.val).eval x + y * (c • z.2.val).eval x = 0 ↔ _
    rw [smul_eq_C_mul,smul_eq_C_mul,eval_mul,eval_mul,eval_C,mul_left_comm y c,← mul_add,
      mul_eq_zero,or_iff_right hc]
    rfl

theorem root_iff (z : Space k n) {x y : k} (h : (E k).toAffine.Nonsingular x y) :
    (poly z).IsRoot x ↔ vanishes z (.some x y h) ∨ vanishes z (-Affine.Point.some x y h) := by
  rw [IsRoot.def,poly,normPoly,eval_add,eval_add,eval_mul,eval_mul,eval_pow,eval_pow,eval_pow,
    eval_X,Affine.Point.neg_some,vanishes,vanishes,Shift.negative,← mul_eq_zero]
  have e := (equation x y).mp h.1
  grind

omit [CharP k 2] in
theorem double_root {z : Space k n} (nz : z ≠ 0) {x : k}
    (a : z.1.val.eval x = 0) (b : z.2.val.eval x = 0) :
    2 ≤ rootMultiplicity x (poly z) := by
  have ha : X - C x ∣ z.1.val := dvd_iff_isRoot.mpr a
  have hb : X - C x ∣ z.2.val := dvd_iff_isRoot.mpr b
  rw [le_rootMultiplicity_iff (nonzero nz),poly,normPoly]
  exact dvd_add (dvd_add (pow_dvd_pow_of_dvd ha 2)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hb 2) _))
    (by rw [pow_two]; exact mul_dvd_mul ha hb)

variable [IsAlgClosed k]

def above (x : k) : Points k := .some x (all_x x).choose (all_x x).choose_spec

def fiber (z : Space k n) (x : k) : Finset (Points k) :=
  ({above x,-above x} : Finset (Points k)).filter (vanishes z)

theorem fiber_mem (z : Space k n) (x : k) (P : Points k) :
    P ∈ fiber z x ↔ (P = above x ∨ P = -above x) ∧ vanishes z P := by
  simp only [fiber,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]

theorem both {z : Space k n} (nz : z ≠ 0) {x : k}
    (a : vanishes z (above x)) (b : vanishes z (-above x)) :
    2 ≤ rootMultiplicity x (poly z) := by
  rw [above,vanishes] at a
  rw [above,Affine.Point.neg_some,vanishes,Shift.negative] at b
  apply double_root nz
  · grind
  · grind

theorem fiber_card {z : Space k n} (nz : z ≠ 0) {x : k} (hx : (poly z).IsRoot x) :
    (fiber z x).card ≤ rootMultiplicity x (poly z) := by
  by_cases e : vanishes z (above x) ∧ vanishes z (-above x)
  · apply le_trans _ (both nz e.1 e.2)
    exact (Finset.card_filter_le _ _).trans (Finset.card_le_two)
  apply le_trans _ ((rootMultiplicity_pos (nonzero nz)).mpr hx)
  apply Finset.card_le_one.mpr
  intro u hu v hv
  rw [fiber_mem] at hu hv
  grind

end
end ACSP.Inversion.HamiltonCurve.Pole
