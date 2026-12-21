import ACSP.SimilarForms
import ACSP.WittMatrix

/-! # Changing two entries of a ternary Hermitian form

If (x,y) has length t in the binary form (u,v), then
(-v conjugate(y), u conjugate(x)) is perpendicular to it
and has length u v t. Allow an extra scaling of the second column.
-/
namespace ACSP.Picard.Sim
open Matrix
open scoped Matrix
noncomputable section
variable {E : Type} [Field E] [StarRing E]
    {u v t x y l : E}

def firstPair (u v x y l : E) : Matrix (Fin 3) (Fin 3) E :=
  !![x, -l*v*star y, 0; y, l*u*star x, 0; 0, 0, 1]

def lastPair (u v x y l : E) : Matrix (Fin 3) (Fin 3) E :=
  !![1, 0, 0; 0, x, -l*v*star y; 0, y, l*u*star x]

variable (hu : star u = u) (hv : star v = v) (hl : star l = l)
    (nt : t ≠ 0) (nl : l ≠ 0) (h : u*x*star x + v*y*star y = t)

set_option maxHeartbeats 900000 in
include hu hv hl nt nl h in
theorem first_pair (w : E) :
    ∃ A : GL (Fin 3) E, pullForm A (diagonal ![u,v,w]) =
      diagonal ![t,l^2*u*v*t,w] := by
  have eq : (firstPair u v x y l).det = l*t := by
    simp [firstPair,det_fin_three]
    linear_combination l*h
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (ne_of_eq_of_ne eq (mul_ne_zero nl nt) : (firstPair u v x y l).det ≠ 0),?_⟩
  change (firstPair u v x y l)ᵀ * diagonal ![u,v,w] *
    (starRingEnd E).mapMatrix (firstPair u v x y l) = _
  have se (z : E) : starRingEnd E z = star z := rfl
  rw [← h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstPair,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply,se,hu,hv,hl] <;> ring

set_option maxHeartbeats 900000 in
include hu hv hl nt nl h in
theorem last_pair (w : E) :
    ∃ A : GL (Fin 3) E, pullForm A (diagonal ![w,u,v]) =
      diagonal ![w,t,l^2*u*v*t] := by
  have eq : (lastPair u v x y l).det = l*t := by
    simp [lastPair,det_fin_three]
    linear_combination l*h
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (ne_of_eq_of_ne eq (mul_ne_zero nl nt) : (lastPair u v x y l).det ≠ 0),?_⟩
  change (lastPair u v x y l)ᵀ * diagonal ![w,u,v] *
    (starRingEnd E).mapMatrix (lastPair u v x y l) = _
  have se (z : E) : starRingEnd E z = star z := rfl
  rw [← h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lastPair,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply,se,hu,hv,hl] <;> ring

end
end ACSP.Picard.Sim
