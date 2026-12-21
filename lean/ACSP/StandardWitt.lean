import ACSP.SimilarForms
import ACSP.UnitaryTranslations
import ACSP.DiagonalForm

/-! # One similarity class of isotropic ternary Hermitian forms -/
namespace ACSP.Picard.Sim
open Matrix Shear
open scoped Matrix
noncomputable section
open Hermitian.QuaternionModel QuasiSplit
variable {E : Type} [Field E] [StarRing E] {c : E}

theorem scale_witt (nc : c ≠ 0) (hc : star c = c) :
    pullForm (gramMatrix ![1,1,Units.mk0 c nc]) (witt c) = c • witt 1 := by
  have st (u : E) : starRingEnd E u = star u := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pullForm,gramMatrix,witt,Matrix.mul_apply,diagonal_apply,st,hc]

theorem one_form {H : Mat E} {A : GL (Fin 3) E} (nc : c ≠ 0) (hc : star c = c)
    (w : pullForm A H = witt c) : ∃ R : GL (Fin 3) E, pullForm R H = c • witt 1 := by
  refine ⟨A * gramMatrix ![1,1,Units.mk0 c nc],?_⟩
  rw [← pull_mul,w,scale_witt nc hc]

end
end ACSP.Picard.Sim
