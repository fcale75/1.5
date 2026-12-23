import ACSP.CubicFromWeierstrass

/-! # Theorem A from the general geometric inputs

Every hypothesis after the Hamilton condition concerns either sheaves
on schemes, arbitrary abelian varieties, or elliptic curves in general.
The cubic, the polarization on its power, the finite quotient and the
application of theta duality are all constructed in this project.
-/
namespace ACSP.Arithmetic.TheoremA
open Hermitian Hermitian.QuaternionModel Module NumberField
open Inversion Inversion.ProjectivePair.Cech
noncomputable section
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [AddCommGroup W] [Module Dᵐᵒᵖ W]
    {σ : F →+* ℝ} (H : RightForm D W) {k : Type} [Field k] [CharP k 2]
    [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]


theorem from_geometry (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (invariants : AbelianInvariants k) (laws : AbelianLaws invariants)
    (model : weierstrassModel invariants) (rank : ellipticEndRank invariants)
    (origin : simpleOriginPolarizes invariants) (closed : principalClosed invariants)
    (quot : separableQuotients k)
    (pic : PicardFunctor) (univ : poincareExistence k) (perfect : thetaPerfection k) :
    occurrence H σ k ∧ infiniteModels H :=
  from_cubic H sig size fix ham quot pic univ perfect
    (geometric_cubic_of_weierstrass invariants model rank origin closed laws pic univ)

end
end ACSP.Arithmetic.TheoremA
