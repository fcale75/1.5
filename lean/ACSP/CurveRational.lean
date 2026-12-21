import ACSP.CurveDoubling
import ACSP.HamiltonRationalAction
import Mathlib.RingTheory.Flat.Localization
/-!
# Rationalizing the two curve endomorphisms

We work in the rationalized ring of endomorphisms of the group
of geometric points. Flatness preserves the inclusion of ℤ under
tensoring with ℚ. A unital map out of the rational Hamilton
division algebra is therefore injective.
-/
namespace ACSP.Inversion.HamiltonCurve
open Module TensorProduct Hermitian.QuaternionModel.Hamilton
open scoped Classical Quaternion nonZeroDivisors
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]

def WithRationals (A : Type) [Ring A] := ℚ ⊗[ℤ] A

namespace WithRationals
variable {A : Type} [Ring A]

instance : Ring (WithRationals A) := inferInstanceAs (Ring (ℚ ⊗[ℤ] A))
instance : Algebra ℚ (WithRationals A) := inferInstanceAs (Algebra ℚ (ℚ ⊗[ℤ] A))

def ofIntegral : A →+* WithRationals A :=
  (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] ℚ ⊗[ℤ] A).toRingHom

instance [CharZero A] : Nontrivial (WithRationals A) := by
  have : Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have inj : Function.Injective (Algebra.linearMap ℤ A) := by
    intro a b h
    apply Int.cast_injective (α := A)
    simpa using h
  have map := Flat.lTensor_preserves_injective_linearMap (M := ℚ) _ inj
  have : Nontrivial (ℚ ⊗[ℤ] ℤ) := (TensorProduct.rid ℤ ℚ).symm.injective.nontrivial
  exact map.nontrivial

def generators (b : QuaternionAlgebra.Basis A (-1:ℤ) 0 (-1)) :
    QuaternionAlgebra.Basis (WithRationals A) (-1:ℚ) 0 (-1) where
  i := ofIntegral b.i
  j := ofIntegral b.j
  k := ofIntegral b.k
  i_mul_i := by rw [← map_mul,b.i_mul_i]; simp
  j_mul_j := by rw [← map_mul,b.j_mul_j]; simp
  i_mul_j := by rw [← map_mul,b.i_mul_j]
  j_mul_i := by rw [← map_mul,b.j_mul_i]; simp

end WithRationals

abbrev RationalEnd (k : Type) [Field k] [CharP k 2] :=
  WithRationals (AddMonoid.End (Points k))

namespace Omega
variable (w : Omega k)

def rational : Rational →ₐ[ℚ] RationalEnd k := (WithRationals.generators w.basis).liftHom

theorem injective : Function.Injective w.rational := by
  have : CharZero (AddMonoid.End (Points k)) := end_char_zero k
  exact w.rational.toRingHom.injective

end Omega
end
end ACSP.Inversion.HamiltonCurve
