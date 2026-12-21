import ACSP.CurveOrder
import Mathlib.Algebra.Star.Rat

/-!
# Rational quaternion algebra and the adjoint

The degree identity implies surjectivity of the rational embedding,
and the adjoint corresponds to quaternion conjugation.
-/
namespace ACSP.Inversion.HamiltonCurve
open Hermitian.QuaternionModel.Hamilton TensorProduct
open scoped Classical Quaternion
noncomputable section
namespace WithRationals
variable {A : Type} [Ring A] [StarRing A]

instance : StarRing (WithRationals A) := inferInstanceAs (StarRing (ℚ ⊗[ℤ] A))

theorem adjoint (x : A) : star (ofIntegral x) = ofIntegral (star x) := by
  change star ((1:ℚ) ⊗ₜ[ℤ] x) = (1:ℚ) ⊗ₜ[ℤ] star x
  rw [star_tmul,star_one]

theorem scalar (x : ℚ) :
    star (algebraMap ℚ (WithRationals A) x) = algebraMap ℚ (WithRationals A) x := by
  change star (x ⊗ₜ[ℤ] (1:A)) = x ⊗ₜ[ℤ] (1:A)
  rw [star_tmul,star_one,star_trivial]

variable [CharZero A] (degree : ∀ f : A, ∃ n : ℕ, f * star f = n)
    (q : QuaternionAlgebra.Basis A (-1:ℤ) 0 (-1))

def action (q : QuaternionAlgebra.Basis A (-1:ℤ) 0 (-1)) :
    Rational →ₐ[ℚ] WithRationals A := (generators q).liftHom

include degree in
theorem conj (x : Rational) : star (action q x) = action q (star x) := by
  have i := Trace.conjugate degree (f := q.i) (by simp)
  have j := Trace.conjugate degree (f := q.j) (by simp)
  have k := Trace.conjugate degree (f := q.k) (by simp)
  simp [action,QuaternionAlgebra.Basis.liftHom,QuaternionAlgebra.Basis.lift,
    generators,Algebra.smul_def,adjoint,i,j,k,scalar]
  rw [Algebra.commutes x.imI,Algebra.commutes x.imJ,Algebra.commutes x.imK]

omit [StarRing A] [CharZero A] in
theorem integer (a b c d : ℤ) :
    action q ⟨(a:ℚ),(b:ℚ),(c:ℚ),(d:ℚ)⟩ = ofIntegral (Trace.sum q a b c d) := by
  simp [action,QuaternionAlgebra.Basis.liftHom,QuaternionAlgebra.Basis.lift,generators,
    Trace.sum,Algebra.smul_def]

include degree in
theorem ontoIntegral (x : A) : ∃ y, action q y = ofIntegral x := by
  obtain ⟨a,b,c,d,h,_⟩ := Trace.coordinates degree q x
  refine ⟨(2:ℚ)⁻¹ • (⟨a,b,c,d⟩ : Rational),?_⟩
  rw [map_smul,integer,← h,map_add,← two_smul ℚ,inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]

include degree in
theorem onto : Function.Surjective (action q) := by
  intro x
  change ℚ ⊗[ℤ] A at x
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨y,h⟩ := ontoIntegral degree q x
    refine ⟨r • y,?_⟩
    rw [map_smul,h]
    change r • ((1:ℚ) ⊗ₜ[ℤ] x) = r ⊗ₜ[ℤ] x
    rw [smul_tmul',smul_eq_mul,mul_one]
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,(map_add _ _ _).trans (congrArg₂ (· + ·) hu hv)⟩

def equiv (degree : ∀ f : A, ∃ n : ℕ, f * star f = n) :
    Rational ≃ₐ[ℚ] WithRationals A :=
  AlgEquiv.ofBijective (action q) ⟨(action q).toRingHom.injective,onto degree q⟩

end WithRationals
end
end ACSP.Inversion.HamiltonCurve
