import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Diagonal elements in the derived subgroup of integral SL₂ -/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
open scoped Matrix commutatorElement
noncomputable section
variable {O : Type} [CommRing O]

abbrev Group₂ (O : Type) [CommRing O] := SpecialLinearGroup (Fin 2) O
def upper (a : O) : Group₂ O := ⟨!![1,a;0,1],by simp [det_fin_two]⟩
def lower (a : O) : Group₂ O := ⟨!![1,0;a,1],by simp [det_fin_two]⟩
def torus (a : Oˣ) : Group₂ O := ⟨!![a.val,0;0,a.inv],by simp [det_fin_two]⟩
def exchange (O : Type) [CommRing O] : Group₂ O := ⟨!![0,-1;1,0],by simp [det_fin_two]⟩

theorem scale (a : Oˣ) (x : O) :
    torus a * upper x = upper (a.val^2*x) * torus a := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torus,upper,Matrix.mul_apply,Fin.sum_univ_two]
  rw [mul_right_comm,sq,mul_assoc a.val a.val,Units.mul_inv, mul_one]

theorem upper_add (x y : O) : upper (x+y) = upper x * upper y := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

variable (two : IsUnit (2 : O)) (three : IsUnit (3 : O))

include two three in
theorem upper_derived (x : O) : upper x ∈ commutator (Group₂ O) := by
  obtain ⟨z,hz⟩ := three.exists_right_inv
  let a : Oˣ := two.unit
  have e : a.val^2 * (z*x) = x + z*x := by
    change (2 : O)^2 * (z*x) = _
    calc
      _ = (3*z)*x + z*x := by ring
      _ = _ := by rw [hz,one_mul]
  have h : ⁅torus a, upper (z*x)⁆ = upper x := by
    rw [commutatorElement_def,scale,e,upper_add,mul_inv_cancel_right,mul_inv_cancel_right]
  rw [← h]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

include two three in
theorem lower_derived (x : O) : lower x ∈ commutator (Group₂ O) := by
  have e : exchange O * upper (-x) = lower x * exchange O := by
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exchange,upper,lower,Matrix.mul_apply,Fin.sum_univ_two]
  have h := (inferInstance : (commutator (Group₂ O)).Normal).conj_mem _
    (upper_derived two three (-x)) (exchange O)
  rwa [e,mul_inv_cancel_right] at h

theorem triple (a : Oˣ) :
    upper a.val * lower (-a.inv) * upper a.val = torus a * (exchange O)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torus,exchange,upper,lower,Matrix.mul_apply,Fin.sum_univ_two]

include two three in
theorem torus_derived (a : Oˣ) : torus a ∈ commutator (Group₂ O) := by
  have h (b : Oˣ) : torus b * (exchange O)⁻¹ ∈ commutator (Group₂ O) := by
    rw [← triple]
    exact mul_mem (mul_mem (upper_derived two three _) (lower_derived two three _))
      (upper_derived two three _)
  have one : torus (1 : Oˣ) = 1 := by
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torus]
  have e := h 1
  rw [one,one_mul] at e
  simpa using (commutator (Group₂ O)).mul_mem (h a) ((commutator (Group₂ O)).inv_mem e)

end
end ACSP.Arithmetic.Dihedral.RankOne
