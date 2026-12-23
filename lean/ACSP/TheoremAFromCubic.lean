import ACSP.ThetaGeometricApplication
import ACSP.CubicQuotientInputs
import ACSP.TheoremA

/-! # Theorem A reduced to the cubic, its powers and their index and degree laws -/
namespace ACSP.Arithmetic.TheoremA
open Hermitian Hermitian.QuaternionModel Module NumberField
open Inversion Inversion.ProjectivePair.Cech
noncomputable section
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [AddCommGroup W] [Module Dᵐᵒᵖ W]
    {σ : F →+* ℝ} (H : RightForm D W) {k : Type} [Field k] [CharP k 2]
    [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

theorem from_cubic (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (q : separableQuotients k)
    (pic : PicardFunctor) (univ : poincareExistence k)
    (perfect : thetaPerfection k) (cubic : geometricCubic k) :
    occurrence H σ k ∧ infiniteModels H :=
  theoremA H sig size fix ham
    (cubic_of_separable_quotients q cubic (pic.varieties univ) (perfect.duality pic))

end
end ACSP.Arithmetic.TheoremA
