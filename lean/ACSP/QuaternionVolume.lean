import ACSP.FiniteQuaternions
import ACSP.SpecialApproximation

/-! # Left multiplication on quaternion coordinates -/
namespace ACSP.Arithmetic.QuaternionVolume
open Matrix
open scoped Quaternion Matrix
noncomputable section
variable {K : Type} [Field K] {a b : K}

def left (x : ℍ[K,a,b]) : Matrix (Fin 4) (Fin 4) K :=
  !![x.re, a*x.imI, b*x.imJ, -(a*b*x.imK) ;
    x.imI, x.re, b*x.imK, -(b*x.imJ) ;
    x.imJ, -(a*x.imK), x.re, a*x.imI ;
    x.imK, -x.imJ, x.imI, x.re]

def coords (x : ℍ[K,a,b]) : Fin 4 → K := ![x.re,x.imI,x.imJ,x.imK]

theorem multiply (x y : ℍ[K,a,b]) : left x *ᵥ coords y = coords (x*y) := by
  funext i
  fin_cases i <;> simp [left,coords,mulVec,dotProduct,Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 800000 in
theorem det_left (x : ℍ[K,a,b]) : (left x).det = (x * star x).re^2 := by
  rw [det_succ_row_zero,Fin.sum_univ_four]
  norm_num [det_fin_three,submatrix_apply,Fin.succAbove,left]
  ring

theorem integral_left (O : Subring K) (ha : a ∈ O) (hb : b ∈ O)
    (x : ℍ[K,a,b]) (hx : ∀ i, coords x i ∈ O) : ∀ i j, left x i j ∈ O := by
  have r : x.re ∈ O := hx 0
  have u : x.imI ∈ O := hx 1
  have v : x.imJ ∈ O := hx 2
  have w : x.imK ∈ O := hx 3
  intro i j
  fin_cases i <;> fin_cases j <;> simp [left]
  all_goals repeat' first | assumption | apply O.neg_mem | apply O.mul_mem

end
end ACSP.Arithmetic.QuaternionVolume
