import ACSP.DihedralProductPairing

/-! # The two by two blocks in an integral symplectic transvection -/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {R : Type} [CommRing R]
local notation "V₂" => (Fin 2 → R)
local notation "M₂" => Matrix (Fin 2) (Fin 2) R

def wedge (x y : V₂) := x 0 * y 1 - x 1 * y 0

def outer (x y : V₂) : M₂ := !![-x 0*y 1,x 0*y 0;-x 1*y 1,x 1*y 0]

theorem outer_apply (x y z : V₂) : outer x y *ᵥ z = wedge y z • x := by
  funext i
  fin_cases i <;> simp [outer,mulVec,dotProduct,Fin.sum_univ_two,wedge] <;> ring

theorem outer_adjugate (x y : V₂) : (outer x y).adjugate = -outer y x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer,adjugate_fin_two] <;> ring

theorem outer_mul (a b c d : V₂) :
    outer a b * outer c d = wedge b c • outer a d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outer,wedge,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem adjugate_sum (A B : M₂) : (A + B).adjugate = A.adjugate + B.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two,add_comm]

theorem outer_map {S : Type} [CommRing S] (f : R →+* S) (a b : V₂) :
    f.mapMatrix (outer a b) = outer (f ∘ a) (f ∘ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer,RingHom.mapMatrix_apply]

end
end ACSP.Arithmetic.Dihedral.RankOne
