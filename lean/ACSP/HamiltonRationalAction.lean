import ACSP.HamiltonRestriction

/-!
# The rational quaternion matrix of an isometry

The original Hermitian space is written as a left module. Conjugate
the coefficients of each vector to get a column over the rational
quaternions. The resulting matrices multiply in the order of composition.
-/
namespace ACSP.Hermitian.QuaternionModel.Hamilton
open Module Matrix QuaternionAlgebra
open scoped Quaternion Matrix
noncomputable section

variable {F D I J : Type} [Field F] [NumberField F] [Ring D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} (ha : B.a = -1) (hb : B.b = -1)
    [Fintype J] [DecidableEq J] (b : Basis J ℚ F)

variable [Fintype I] [DecidableEq I] {d : I → Fˣ}

theorem coeff_mul (x : Rational) (y : D) (j : J) :
    component B (b.coord j) (extend ha hb x * y) = x * component B (b.coord j) y := by
  have h := extract ha hb b (fun l => x * component B (b.coord l) y) j
  simp only [map_mul, mul_assoc, ← Finset.mul_sum, expand] at h
  exact h

def axis (p : I × J) : I → D := Pi.single p.1 (algebraMap F D (b p.2))

def coord (B : QuaternionModel F D) (p : I × J) : (I → D) →+ Rational :=
  (component B (b.coord p.2)).comp (Pi.evalAddMonoidHom _ p.1)

theorem resolution (v : I → D) :
    ∑ p : I × J, extend ha hb (coord b B p v) • axis b p = v := by
  funext i
  rw [Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_eq_single i]
  · simp only [Finset.sum_apply, Pi.smul_apply, axis, Pi.single_eq_same, smul_eq_mul]
    exact expand ha hb b (v i)
  · intro l _ h
    simp [Finset.sum_apply, axis, Pi.single_eq_of_ne (Ne.symm h)]
  · simp

omit [Fintype J] [Fintype I] in
theorem coord_axis (B : QuaternionModel F D) (p q : I × J) :
    coord b B p (axis b q) = if p = q then 1 else 0 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨l,m⟩ := q
  by_cases h : i = l
  · subst l
    change component B (b.coord j) ((Pi.single i (algebraMap F D (b m)) : I → D) i) = _
    rw [Pi.single_eq_same]
    by_cases e : m = j
    · subst m
      ext <;> simp [component, Basis.coord_apply]
    · ext <;> simp [component, Basis.coord_apply, Ne.symm e]
  · simp [coord, axis, h]

def columns (B : QuaternionModel F D) (g : (B.hermitian d).group) :
    Matrix (I × J) (I × J) Rational :=
  of fun p q => star (coord b B p (g.val (axis b q)))

include ha hb in
theorem columns_mul (g h : (B.hermitian d).group) :
    columns b B (g * h) = columns b B g * columns b B h := by
  ext p q : 1
  change star (coord b B p (g.val (h.val (axis b q)))) = _
  rw [← resolution ha hb b (h.val (axis b q)), map_sum, map_sum, star_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul]
  change star (component B (b.coord p.2)
    (extend ha hb (coord b B a (h.val (axis b q))) * g.val (axis b a) p.1)) = _
  rw [coeff_mul, star_mul]
  rfl

def action (ha : B.a = -1) (hb : B.b = -1) (d : I → Fˣ) :
    (B.hermitian d).group →* Matrix (I × J) (I × J) Rational where
  toFun := columns b B
  map_mul' := columns_mul ha hb b
  map_one' := by
    ext p q : 1
    change star (coord b B p (axis b q)) = _
    rw [coord_axis, Matrix.one_apply]
    split <;> simp

theorem faithful (d : I → Fˣ) : Function.Injective (action b ha hb d) := by
  intro g h eq
  have hv (q : I × J) : g.val (axis b q) = h.val (axis b q) := by
    rw [← resolution ha hb b (g.val (axis b q)), ← resolution ha hb b (h.val (axis b q))]
    apply Finset.sum_congr rfl
    intro p _
    have hc : coord b B p (g.val (axis b q)) = coord b B p (h.val (axis b q)) :=
      star_injective (congrArg (fun M : Matrix (I × J) (I × J) Rational => M p q) eq)
    rw [hc]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [← resolution ha hb b v, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul, map_smul, hv]

end
end ACSP.Hermitian.QuaternionModel.Hamilton
