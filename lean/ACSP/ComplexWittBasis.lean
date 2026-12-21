import ACSP.SimilarForms
import ACSP.UnitaryTranslations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# A complex basis for the distinguished real place

Take columns proportional to (1,0,-1/2), (0,1,0), (1,0,1/2).
The three scale factors are the positive square roots of the
absolute values of the diagonal entries.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
open Sim QuasiSplit Shear

def basisMatrix (u v w : ℝ) : Mat ℂ :=
  !![(u:ℂ),0,(w:ℂ);0,(v:ℂ),0;-(u:ℂ)/2,0,(w:ℂ)/2]

theorem basis_det (u v w : ℝ) :
    (basisMatrix u v w).det = (u:ℂ) * (v:ℂ) * (w:ℂ) := by
  simp [basisMatrix,Matrix.det_fin_three]
  ring

theorem basis_form (u v w : ℝ) :
    (basisMatrix u v w)ᵀ * witt (1:ℂ) * (starRingEnd ℂ).mapMatrix (basisMatrix u v w) =
      diagonal ![-(u:ℂ)^2,(v:ℂ)^2,(w:ℂ)^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisMatrix,witt,Matrix.mul_apply,Fin.sum_univ_succ,show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1 + 1 by norm_num,map_add,map_one]] <;> ring

theorem complex_basis (d : Fin 3 → ℝ) (neg : d 0 < 0) (pos : ∀ i, i ≠ 0 → 0 < d i) :
    ∃ R : GL (Fin 3) ℂ, pullForm R (witt (1:ℂ)) = diagonal (fun i => (d i : ℂ)) := by
  have a := neg_pos.mpr neg
  have b := pos 1 (by decide)
  have c := pos 2 (by decide)
  let u := Real.sqrt (-d 0)
  let v := Real.sqrt (d 1)
  let w := Real.sqrt (d 2)
  have nd : (basisMatrix u v w).det ≠ 0 := by
    rw [basis_det]
    exact mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr a).ne')
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr b).ne'))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr c).ne')
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ nd,?_⟩
  change (basisMatrix u v w)ᵀ * _ * (starRingEnd ℂ).mapMatrix (basisMatrix u v w) = _
  rw [basis_form]
  congr 1
  funext i
  fin_cases i <;> simp [u,v,w,← Complex.ofReal_pow,Real.sq_sqrt,a.le,b.le,c.le]

end
end ACSP.Picard.NegativeLines
