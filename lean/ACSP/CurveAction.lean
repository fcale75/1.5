import ACSP.CurveRational
import ACSP.RationalPolarization
import ACSP.CurveProjective

namespace ACSP.Inversion.HamiltonCurve.Omega
open Module Hermitian Hermitian.QuaternionModel.Hamilton
open scoped Classical Matrix Quaternion
noncomputable section
variable {k F D I J : Type} [Field k] [CharP k 2] [IsAlgClosed k] [Field F] [NumberField F]
    [Ring D] [StarRing D] [Algebra F D] {B : QuaternionModel F D} (w : Omega k)
    (ha : B.a = -1) (hb : B.b = -1) [Fintype J] [DecidableEq J] (b : Basis J ℚ F)
    [Fintype I] [DecidableEq I] (d : I → Fˣ)

def matrixAction : (B.hermitian d).group →* Matrix (I × J) (I × J) (RationalEnd k) :=
  w.rational.toRingHom.mapMatrix.toMonoidHom.comp (action b ha hb d)

theorem matrix_faithful : Function.Injective (w.matrixAction ha hb b d) := by
  intro g h e
  apply faithful ha hb b d
  ext p q : 1
  exact w.injective (congrArg (fun M : Matrix (I × J) (I × J) (RationalEnd k) => M p q) e)

omit [IsAlgClosed k] in
theorem preserves_form (g : (B.hermitian d).group) :
    w.rational.toRingHom.mapMatrix (action b ha hb d g)ᴴ *
      w.rational.toRingHom.mapMatrix (polarization b d) * w.matrixAction ha hb b d g =
        w.rational.toRingHom.mapMatrix (polarization b d) := by
  have h := congrArg w.rational.toRingHom.mapMatrix (invariant ha hb b g)
  rw [map_mul,map_mul] at h
  exact h

end
end ACSP.Inversion.HamiltonCurve.Omega
