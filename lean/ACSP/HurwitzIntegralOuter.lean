import ACSP.HurwitzInflationCriterion

/-! # Two integral root elements on the hyperbolic plane

Write u for a pure quaternion reducing to E₂₁. Then i+u
reduces to E₁₂. With the chosen order of the symplectic
coordinates the lower left quaternion -u gives the upper
shear of parameter -1 on the first pair. The upper right
quaternion i+u gives the opposite shear of parameter 1.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

def outerSign : Linear := checked (D (-1) 1) (by decide +kernel)

def bottom (u : Q) : M := !![1,0,0;0,1,0;-u,0,1]

def pureThree : Q := i+j+k+k
def pureFive : Q := i+i+k

def topThree : Linear := checked (T 0 (i + pureThree)) (by decide +kernel)
def topFive : Linear := checked (T 0 (i + pureFive)) (by decide +kernel)
def bottomThree : Linear := checked (bottom pureThree) (by decide +kernel)
def bottomFive : Linear := checked (bottom pureFive) (by decide +kernel)

theorem outer_commutes (x : Linear) (u : Q)
    (h : mat x = T 0 (i + u) ∨ mat x = bottom u) : Commute outerSign x := by
  apply mat_inj
  rw [mat_mul,mat_mul,outerSign,underlying]
  rcases h with h | h <;> rw [h] <;> ext r s <;>
    fin_cases r <;> fin_cases s <;>
    simp [D,T,bottom,Matrix.mul_apply,Fin.sum_univ_succ]

end
end ACSP.Hurwitz.Arithmetic
