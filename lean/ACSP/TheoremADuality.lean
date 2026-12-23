import ACSP.TheoremAPicard
import ACSP.PrincipalDualIsomorphism

/-! # Theorem A using the general duality theorem

The closed immersion attached to a principal polarization follows
from duality and the theorem of the cube.
-/
namespace ACSP.Arithmetic.TheoremA
open Hermitian Hermitian.QuaternionModel Module NumberField
open Inversion Inversion.ProjectivePair.Cech IntegralRows Principal
noncomputable section
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [AddCommGroup W] [Module Dᵐᵒᵖ W]
    {σ : F →+* ℝ} (H : RightForm D W) {k : Type} [Field k] [CharP k 2]
    [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]


theorem from_duality (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (invariants : AbelianInvariants k) (laws : AbelianLaws invariants)
    (model : weierstrassModel invariants) (rank : ellipticEndRank invariants)
    (origin : simpleOriginPolarizes invariants)
    (quot : separableQuotients k)
    (univ : poincareExistence k) (perfect : thetaPerfection k) :
    occurrence H σ k ∧ infiniteModels H :=
  from_abelian_varieties H sig size fix ham invariants laws model rank origin
    laws.principalClosed quot univ perfect

theorem integral_from_duality (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (invariants : AbelianInvariants k) (laws : AbelianLaws invariants)
    (model : weierstrassModel invariants) (rank : ellipticEndRank invariants)
    (origin : simpleOriginPolarizes invariants)
    (quot : separableQuotients k)
    (univ : poincareExistence k) (perfect : thetaPerfection k)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.matrixModel R (definingAction H.left)) :
    atIntegralModel H R σ k ∧ Infinite (Kernel.Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  obtain ⟨occ,inf⟩ := from_duality H sig size fix ham invariants laws model rank
    origin quot univ perfect
  exact ⟨occurrence.integral H R matrix occ,inf R matrix⟩

end
end ACSP.Arithmetic.TheoremA

