import ACSP.CurveQuaternion
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic

/-!
# The two generators act by projective linear substitutions

The homogeneous cubic is preserved as a polynomial. In particular
the formulas work over test algebras with nilpotents. Each matrix
has order dividing four and fixes the point at infinity.
-/
namespace ACSP.Inversion.HamiltonCurve.Shift
open WeierstrassCurve Matrix MvPolynomial
open scoped Matrix
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (u : Shift k)

def matrix : Matrix (Fin 3) (Fin 3) k :=
  !![1,0,u.a; u.a^2,1,u.b; 0,0,1]

def negation (k : Type) [Field k] : Matrix (Fin 3) (Fin 3) k :=
  !![1,0,0; 0,1,1; 0,0,1]

theorem square_matrix : u.matrix * u.matrix = negation k := by
  have h := u.cube
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,negation,Matrix.mul_apply,Fin.sum_univ_three] <;> grind

theorem fourth : u.matrix^4 = 1 := by
  rw [show 4 = 2+2 from rfl,pow_add,pow_two,u.square_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negation,Matrix.mul_apply,Fin.sum_univ_three]
  grind

omit [CharP k 2] in
theorem infinity : u.matrix *ᵥ ![0,1,0] = ![0,1,0] := by
  funext i
  fin_cases i <;> simp [matrix,mulVec,dotProduct,Fin.sum_univ_three]

omit [CharP k 2] in
theorem affine (x y : k) :
    u.matrix *ᵥ ![x,y,1] = ![x+u.a,u.ordinate x y,1] := by
  funext i
  fin_cases i <;> simp [matrix,mulVec,dotProduct,Fin.sum_univ_three,ordinate,add_comm]

variable {R : Type} [CommRing R] [Algebra k R]
omit [CharP k 2] in
theorem coordinates (p : Fin 3 → R) :
    u.matrix.map (algebraMap k R) *ᵥ p =
    ![p 0 + algebraMap k R u.a * p 2,
      p 1 + algebraMap k R u.a ^ 2 * p 0 + algebraMap k R u.b * p 2,p 2] := by
  funext i
  fin_cases i <;> simp [matrix,mulVec,dotProduct,Fin.sum_univ_three,add_comm]

theorem homogeneous (p : Fin 3 → R) :
    eval₂Hom (algebraMap k R) (u.matrix.map (algebraMap k R) *ᵥ p) (E k).toProjective.polynomial =
      eval₂Hom (algebraMap k R) p (E k).toProjective.polynomial := by
  have a : (algebraMap k R u.a)^3 = 1 := by rw [← map_pow,u.cube,map_one]
  have b : (algebraMap k R u.b)^2 + algebraMap k R u.b = 1 := by
    rw [← map_pow,← map_add,u.trace,map_one]
  have two : (2:R) = 0 := by rw [← map_ofNat (algebraMap k R) 2,CharTwo.two_eq_zero,map_zero]
  rcases subsingleton_or_nontrivial R with h | h
  · exact h.elim _ _
  have : CharP R 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using two)
  rw [u.coordinates]
  simp only [Projective.polynomial,E,toProjective,map_sub,map_add,map_mul,map_pow]
  simp
  grind

end
end ACSP.Inversion.HamiltonCurve.Shift
