import ACSP.HamiltonRationalAction

/-!
# The polarization over the rational Hamilton algebra

The Gram matrix on the rational basis is block diagonal with
entries Tr(dᵢ bⱼ bₗ). In the endomorphism algebra of the power
of the elliptic curve, duality under the principal polarizations
is conjugate transpose.
-/
namespace ACSP.Hermitian.QuaternionModel.Hamilton
open Module Matrix QuaternionAlgebra
open scoped Quaternion Matrix
noncomputable section

variable {F D I J : Type} [Field F] [NumberField F] [Ring D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} (ha : B.a = -1) (hb : B.b = -1)
    [Fintype J] [DecidableEq J] (b : Basis J ℚ F)

variable [Fintype I] [DecidableEq I] {d : I → Fˣ}

def value (d : I → Fˣ) (p q : I × J) : F :=
  if p.1 = q.1 then (d p.1).val * b p.2 * b q.2 else 0

def polarization (d : I → Fˣ) : Matrix (I × J) (I × J) Rational :=
  of fun p q => algebraMap ℚ Rational (Algebra.trace ℚ F (value b d p q))

omit [DecidableEq J] [Fintype J] in
theorem axis_pair (B : QuaternionModel F D) (d : I → Fˣ) (p q : I × J) :
    (B.hermitian d).h (axis b p) (axis b q) = algebraMap F D (value b d p q) := by
  simp only [axis, hermitian, Pi.single_apply, value]
  rw [Finset.sum_eq_single p.1]
  · by_cases h : p.1 = q.1
    · simp only [h, ite_true, B.star_scalar, ← map_mul, mul_comm (b p.2) (d q.1).val]
    · simp [h]
  · intro j _ ne
    rw [ite_eq_right ne, zero_mul, zero_mul]
  · simp

omit [NumberField F] [DecidableEq J] [DecidableEq I] in
private theorem sum_pair (B : QuaternionModel F D) (d : I → Fˣ)
    (x y : I × J → I → D) :
    (B.hermitian d).h (∑ p, x p) (∑ q, y q) =
      ∑ q, ∑ p, (B.hermitian d).h (x p) (y q) := by
  let H := B.hermitian d
  let l : (I → D) →+ D := AddMonoidHom.mk' (H.h (∑ p, x p)) (H.add_right _)
  change l (∑ q, y q) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  let m : (I → D) →+ D := AddMonoidHom.mk' (fun z => H.h z (y q)) (fun a c => H.add a c _)
  exact map_sum m x Finset.univ

include ha hb in
theorem trace_pair (d : I → Fˣ) (v w : I → D) :
    component B (Algebra.trace ℚ F) ((B.hermitian d).h v w) =
      ∑ q, (∑ p, coord b B p v * polarization b d p q) * star (coord b B q w) := by
  let x (p : I × J) : I → D := extend ha hb (coord b B p v) • axis b p
  let y (p : I × J) : I → D := extend ha hb (coord b B p w) • axis b p
  have eq : (B.hermitian d).h v w = ∑ q, ∑ p, (B.hermitian d).h (x p) (y q) := by
    rw [← sum_pair]
    unfold x y
    rw [resolution, resolution]
  rw [eq, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  unfold x y
  rw [Form.mul_right, Form.mul, axis_pair, component_sandwich]
  rfl

omit [Fintype J] [DecidableEq J] in
theorem polarization_axis (B : QuaternionModel F D) (p q : I × J) :
    component B (Algebra.trace ℚ F) ((B.hermitian d).h (axis b p) (axis b q)) =
      polarization b d p q := by
  rw [axis_pair]
  ext <;> simp [component, polarization]

theorem invariant (g : (B.hermitian d).group) :
    (action b ha hb d g)ᴴ * polarization b d * action b ha hb d g = polarization b d := by
  ext p q : 1
  have h := trace_pair ha hb b d (g.val (axis b p)) (g.val (axis b q))
  rw [g.property, polarization_axis] at h
  change ((columns b B g)ᴴ * polarization b d * columns b B g) p q = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, columns, of_apply, star_star]
  exact h.symm

end
end ACSP.Hermitian.QuaternionModel.Hamilton
