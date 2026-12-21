import ACSP.TowerExclusion

/-!
# Lifting the trace-zero residue directions to SL₃

If X has trace zero modulo π, the determinant of 1+π^m X
is one modulo π^(m+1), for m ≥ 1. Divide the first row
by that determinant. This preserves the specified residue
matrix and gives determinant exactly one.
-/
namespace ACSP.Picard
open Shear Matrix
open scoped Matrix

variable {R : Type*} [CommRing R] {t : ℕ} [Fact t.Prime]
    {π : R} {r : R →+* ZMod t}

theorem determinant_error (kernel : ∀ x, r x = 0 → π ∣ x) (m : ℕ)
    (X : Mat R) (tr : trace (r.mapMatrix X) = 0) :
    ∃ z : R, det (1 + π^(m+1) • X) = 1 + π^(m+1) * (π*z) := by
  have red : r (trace X) = 0 := by
    rw [← tr,Matrix.trace,map_sum]
    rfl
  obtain ⟨w,hw⟩ := kernel _ red
  rw [det_one_add_smul,hw]
  generalize Polynomial.eval (π^(m+1)) _ = c
  exact ⟨w + c * π^m,by rw [pow_succ]; ring⟩

theorem lift_trace_zero (units : ∀ a, r a ≠ 0 → IsUnit a)
    (red : r π = 0) (kernel : ∀ a, r a = 0 → π ∣ a)
    (m : ℕ) (X : Mat R) (tr : trace (r.mapMatrix X) = 0) :
    ∃ Y : Mat R, r.mapMatrix Y = r.mapMatrix X ∧ det (1 + π^(m+1) • Y) = 1 := by
  let b := π^(m+1)
  let A := (1 + b • X : Mat R)
  obtain ⟨z,eq⟩ := determinant_error kernel m X tr
  have un : IsUnit A.det := by
    apply units
    unfold A b
    rw [eq,map_add,map_one,map_mul,map_pow,red,zero_pow (Nat.succ_ne_zero _),zero_mul,add_zero]
    exact one_ne_zero
  obtain ⟨u,hu⟩ := un.exists_left_inv
  have diff : 1 + b * (π * (-z*u)) = u := by
    change A.det = 1 + b * (π*z) at eq
    rw [eq] at hu
    linear_combination -hu
  let E : Mat R := diagonal ![-z*u,0,0]
  have det : (1 + b • π • E).det = u := by
    unfold E
    rw [← diagonal_smul,← diagonal_smul,← diagonal_one,diagonal_add,det_diagonal,
      Fin.prod_univ_three]
    simpa using diff
  refine ⟨X + π • (E*A),?_,?_⟩
  · ext i j
    change r (X i j + π * (E*A) i j) = r (X i j)
    rw [map_add,map_mul,red,zero_mul,add_zero]
  have e : 1 + b • (X + π • (E*A)) = (1 + b • π • E) * A := by
    rw [smul_add,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.smul_mul,← add_assoc]
  rw [e,det_mul,det,hu]

end ACSP.Picard
