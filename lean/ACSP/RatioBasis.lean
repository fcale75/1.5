import ACSP.DiagonalRatios
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Choosing the basis at the place of increasing depth

The characteristic polynomial at one element is enough. If a
matrix has distinct roots a,b, take as rows u(A−b) and u(A−a)
where u and uA are independent.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
variable {G k : Type} [Group G] [Field k] [CharP k 2]

theorem diagonalize (A : Matrix (Fin 2) (Fin 2) k) {a b : k} (ne : a ≠ b)
    (tr : A.trace = a+b) (det : A.det = a*b) :
    ∃ B : GL (Fin 2) k, B.val * A = diagonal ![a,b] * B.val := by
  rw [trace_fin_two] at tr
  rw [det_fin_two] at det
  let f := fun x y => x*A 0 0 + y*A 1 0
  let g := fun x y => x*A 0 1 + y*A 1 1
  have good : ∃ x y, x * g x y - y * f x y ≠ 0 := by
    by_cases h : A 0 1 ≠ 0
    · exact ⟨1,0,by simpa [g] using h⟩
    by_cases l : A 1 0 ≠ 0
    · exact ⟨0,1,by simpa [f] using l⟩
    have diff : A 1 1 ≠ A 0 0 := by
      intro e
      rw [e,CharTwo.add_self_eq_zero,eq_comm,CharTwo.add_eq_zero] at tr
      exact ne tr
    exact ⟨1,1,by simpa [f,g,not_ne_iff.mp l,not_ne_iff.mp h,sub_eq_zero] using diff⟩
  obtain ⟨x,y,nz⟩ := good
  let B := !![f x y - b*x,g x y - b*y; f x y - a*x,g x y - a*y]
  have d : B.det = (a-b) * (x * g x y - y * f x y) := by
    simp [B,det_fin_two]
    ring
  have unit := (isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr
    (d.symm ▸ mul_ne_zero (sub_ne_zero.mpr ne) nz))
  refine ⟨unit.unit,?_⟩
  rw [IsUnit.unit_spec]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B,f,g,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination (x*A 0 0 + y*A 1 0) * tr - x * det
  · linear_combination (x*A 0 1 + y*A 1 1) * tr - y * det
  · linear_combination (x*A 0 0 + y*A 1 0) * tr - x * det
  · linear_combination (x*A 0 1 + y*A 1 1) * tr - y * det

theorem basis_of_traces (ρ : G →* GL (Fin 2) k) (w : G) {a b : kˣ} (ne : a ≠ b)
    (tr : (ρ w).val.trace = a.val+b.val) (det : (ρ w).val.det = a.val*b.val) :
    ∃ B, (basisChange ρ B w).val = diagonal ![a.val,b.val] := by
  obtain ⟨B,h⟩ := diagonalize _ (fun e => ne (Units.ext e)) tr det
  refine ⟨B,?_⟩
  change (B * ρ w * B⁻¹).val = _
  rw [Units.val_mul,Units.val_mul,h,Matrix.mul_assoc,← Units.val_mul,
    mul_inv_cancel,Units.val_one,Matrix.mul_one]

end
end ACSP.TwoLines
