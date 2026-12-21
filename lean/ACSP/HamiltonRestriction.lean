import ACSP.DiagonalForm
import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Restriction of scalars for the Hamilton algebra

Extend rational quaternions to F and apply rational linear functionals
to each of the four components. The coordinate functionals of a basis
give the inverse to expansion. The trace functional gives the entries
of the polarization.
-/
namespace ACSP.Hermitian.QuaternionModel.Hamilton
open Module Matrix QuaternionAlgebra
open scoped Quaternion Matrix
noncomputable section

variable {F D I J : Type} [Field F] [NumberField F] [Ring D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} (ha : B.a = -1) (hb : B.b = -1)
    [Fintype J] [DecidableEq J] (b : Basis J ℚ F)

abbrev Rational := ℍ[ℚ, -1, -1]

def extend (ha : B.a = -1) (hb : B.b = -1) : Rational →+* D :=
  B.equiv.symm.toAlgHom.toRingHom.comp
    { toFun := fun x => ⟨x.re, x.imI, x.imJ, x.imK⟩
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp
      map_add' := by intros; ext <;> simp
      map_mul' := by intros; ext <;> simp [ha, hb, sub_eq_add_neg] }

theorem extend_eq (x : Rational) :
    B.equiv (extend ha hb x) = ⟨x.re, x.imI, x.imJ, x.imK⟩ :=
  B.equiv.apply_symm_apply _

theorem extend_star (x : Rational) : extend ha hb (star x) = star (extend ha hb x) := by
  apply B.equiv.injective
  rw [B.conj, extend_eq, extend_eq]
  ext <;> simp

def component (B : QuaternionModel F D) (f : F →ₗ[ℚ] ℚ) : D →+ Rational where
  toFun x := ⟨f (B.equiv x).re, f (B.equiv x).imI, f (B.equiv x).imJ, f (B.equiv x).imK⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp

theorem component_mul (f : F →ₗ[ℚ] ℚ) (x : Rational) (a : F) :
    component B f (extend ha hb x * algebraMap F D a) = x * algebraMap ℚ Rational (f a) := by
  have e (q : ℚ) : f (↑q * a) = q * f a := by
    change f (algebraMap ℚ F q * a) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [← Algebra.commutes (f a) x, ← Algebra.smul_def]
  ext <;> simp [component, extend_eq, e, mul_comm (f a)]

theorem component_sandwich (f : F →ₗ[ℚ] ℚ) (x y : Rational) (a : F) :
    component B f (extend ha hb x * algebraMap F D a * star (extend ha hb y)) =
      x * algebraMap ℚ Rational (f a) * star y := by
  rw [← extend_star, mul_assoc, Algebra.commutes, ← mul_assoc, ← map_mul, component_mul,
    mul_assoc, mul_assoc, Algebra.commutes]

omit [Fintype J] [DecidableEq J] in
theorem separate {x y : D} (h : ∀ j, component B (b.coord j) x = component B (b.coord j) y) :
    x = y := by
  apply B.equiv.injective
  exact QuaternionAlgebra.ext (b.ext_elem (fun j => congrArg re (h j)))
    (b.ext_elem (fun j => congrArg imI (h j))) (b.ext_elem (fun j => congrArg imJ (h j)))
    (b.ext_elem (fun j => congrArg imK (h j)))

theorem extract (v : J → Rational) (j : J) :
    component B (b.coord j) (∑ l, extend ha hb (v l) * algebraMap F D (b l)) = v j := by
  rw [map_sum, Finset.sum_eq_single j]
  · rw [component_mul, Basis.coord_apply, Basis.repr_self_apply, ite_eq_left rfl, map_one, mul_one]
  · intro l _ ne
    rw [component_mul, Basis.coord_apply, Basis.repr_self_apply, ite_eq_right ne, map_zero, mul_zero]
  · simp

theorem expand (x : D) :
    ∑ l, extend ha hb (component B (b.coord l) x) * algebraMap F D (b l) = x := by
  apply separate b (B := B)
  intro j
  exact extract ha hb b (fun l => component B (b.coord l) x) j

end
end ACSP.Hermitian.QuaternionModel.Hamilton
