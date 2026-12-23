import ACSP.LineHomEvaluation
import ACSP.TheoremAGeometry
import ACSP.TheoremAIntegral

/-! # Theorem A with only representability left in the Picard group input

Line bundle classes, tensor product, duals and pullback have been constructed
for every scheme. The relative Picard scheme with its universal bundle
is still supplied by the geometric representability theorem.
-/
namespace ACSP.Arithmetic.TheoremA
open Hermitian Hermitian.QuaternionModel Module NumberField
open Inversion Inversion.ProjectivePair.Cech IntegralRows Principal
noncomputable section
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [AddCommGroup W] [Module Dᵐᵒᵖ W]
    {σ : F →+* ℝ} (H : RightForm D W) {k : Type} [Field k] [CharP k 2]
    [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]


theorem from_abelian_varieties (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (invariants : AbelianInvariants k) (laws : AbelianLaws invariants)
    (model : weierstrassModel invariants) (rank : ellipticEndRank invariants)
    (origin : simpleOriginPolarizes invariants) (closed : principalClosed invariants)
    (quot : separableQuotients k)
    (univ : poincareExistence k) (perfect : thetaPerfection k) :
    occurrence H σ k ∧ infiniteModels H :=
  from_geometry H sig size fix ham invariants laws model rank origin closed quot
    LineHom.picardGroupFunctor univ perfect

theorem integral_from_abelian_varieties (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (invariants : AbelianInvariants k) (laws : AbelianLaws invariants)
    (model : weierstrassModel invariants) (rank : ellipticEndRank invariants)
    (origin : simpleOriginPolarizes invariants) (closed : principalClosed invariants)
    (quot : separableQuotients k)
    (univ : poincareExistence k) (perfect : thetaPerfection k)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.matrixModel R (definingAction H.left)) :
    atIntegralModel H R σ k ∧ Infinite (Kernel.Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  obtain ⟨occ,inf⟩ := from_abelian_varieties H sig size fix ham invariants laws model rank
    origin closed quot univ perfect
  exact ⟨occurrence.integral H R matrix occ,inf R matrix⟩

end
end ACSP.Arithmetic.TheoremA
