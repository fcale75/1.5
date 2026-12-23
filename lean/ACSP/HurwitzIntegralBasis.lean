import ACSP.HurwitzIntegralGroup

/-! # An integral orthogonal basis for the anti-diagonal form

The columns (1,1,-1), (1,1,0), (0,-1,1) have norms -1,1,1.
The change of basis and its inverse are integral even at 2.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Matrix
noncomputable section

def basisJ : M := !![1,1,0;1,1,-1;-1,0,1]
def inverseJ : M := !![1,-1,-1;0,1,1;1,-1,0]
def diagonalJ : M := !![-1,0,0;0,1,0;0,0,1]

theorem basisJ_integral : Integral basisJ := integral_of_check _ (by decide +kernel)
theorem inverseJ_integral : Integral inverseJ := integral_of_check _ (by decide +kernel)
theorem basisJ_inverse : basisJ * inverseJ = 1 := by decide +kernel
theorem inverseJ_basis : inverseJ * basisJ = 1 := by decide +kernel
theorem basisJ_form : basisJ.conjTranspose * J * basisJ = diagonalJ := by decide +kernel

end
end ACSP.Hurwitz.Arithmetic
