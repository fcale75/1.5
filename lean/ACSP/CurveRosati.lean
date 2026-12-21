import ACSP.CurveDual
import ACSP.CurveAction

/-!
# Adjoint of the matrix representation on a power of E
-/
namespace ACSP.Inversion.HamiltonCurve.Omega.EndRing
open Module Hermitian Hermitian.QuaternionModel.Hamilton
open scoped Classical Matrix Quaternion
noncomputable section
variable {k A : Type} [Field k] [CharP k 2] [IsAlgClosed k] [Ring A] [StarRing A]
    {w : Omega k} (S : EndRing w A)

def rationalEquiv : Rational ≃ₐ[ℚ] WithRationals A :=
  letI : CharZero A := S.characteristic
  WithRationals.equiv S.basis S.degree

theorem dual (x : Rational) : star (S.rationalEquiv x) = S.rationalEquiv (star x) := by
  let : CharZero A := S.characteristic
  exact WithRationals.conj S.degree S.basis x

variable {P : Type} [Fintype P] [DecidableEq P]

def matrices : Matrix P P Rational →+* Matrix P P (WithRationals A) :=
  S.rationalEquiv.toAlgHom.toRingHom.mapMatrix

theorem adjoint (M : Matrix P P Rational) : (S.matrices M)ᴴ = S.matrices Mᴴ := by
  ext p r : 1
  exact S.dual (M r p)

variable {F D I J : Type} [Field F] [NumberField F]
    [Ring D] [StarRing D] [Algebra F D] {B : QuaternionModel F D}
    (ha : B.a = -1) (hb : B.b = -1) [Fintype J] [DecidableEq J] (b : Basis J ℚ F)
    [Fintype I] [DecidableEq I] (d : I → Fˣ)

def representation : (B.hermitian d).group →* Matrix (I × J) (I × J) (WithRationals A) :=
  S.matrices.toMonoidHom.comp (action b ha hb d)

theorem injective : Function.Injective (S.representation ha hb b d) := by
  intro g h e
  apply Hermitian.QuaternionModel.Hamilton.faithful ha hb b d
  ext p r : 1
  exact S.rationalEquiv.injective
    (congrArg (fun M : Matrix (I × J) (I × J) (WithRationals A) => M p r) e)

theorem isometry (g : (B.hermitian d).group) :
    (S.representation ha hb b d g)ᴴ * S.matrices (polarization b d) *
      S.representation ha hb b d g = S.matrices (polarization b d) := by
  change (S.matrices (action b ha hb d g))ᴴ * S.matrices (polarization b d) *
    S.matrices (action b ha hb d g) = _
  rw [S.adjoint,← map_mul,← map_mul,invariant ha hb b g]

end
end ACSP.Inversion.HamiltonCurve.Omega.EndRing
