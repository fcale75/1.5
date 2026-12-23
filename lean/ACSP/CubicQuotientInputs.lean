import ACSP.GeometricCubic
import ACSP.AbelianIsogenyQuotient
import ACSP.IsogenyKernelScheme

/-! # The three remaining geometric applications in Theorem A -/
namespace ACSP.Inversion.ProjectivePair.Cech
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k]

theorem cubic_of_separable_quotients (q : separableQuotients k)
    (cubic : geometricCubic k)
    (picard : picardVarieties k) (theta : thetaDuality k) : CubicTheorems k :=
  GeometricInputs.cubicTheorems ⟨cubic,q.affine,picard,theta⟩

end
end ACSP.Inversion.ProjectivePair.Cech
