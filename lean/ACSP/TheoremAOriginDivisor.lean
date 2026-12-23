import ACSP.CubicIdentityDivisor

/-! # Theorem A with the same origin divisor theorem as Theorem C -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]

theorem geometric_cubic_from_divisor (D : AbelianInvariants k)
    (model : weierstrassModel D)
    (origin : ACSP.Arithmetic.Dihedral.ellipticOrigin D) (closed : principalClosed D)
    (laws : AbelianLaws D) (pic : PicardFunctor) (univ : poincareExistence k) :
    geometricCubic k := by
  obtain ⟨X,grp,pr,geom,u,j,op,dim,base,points⟩ := model (HamiltonCurve.E k)
  have := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  refine ⟨X,grp,pr,geom,u,j,op,base,points,curveEnd.rank_bound u (affineModel u j base points),?_⟩
  intro A _ R T O charts
  have pol := principal_of_origin O T laws origin dim charts
  exact ⟨closed.on_curve O T pol,geometric_index_of_abelian_laws O T laws pic univ dim pol charts⟩

end
end ACSP.Inversion.ProjectivePair.Cech

namespace ACSP.Arithmetic.TheoremA
open Hermitian Hermitian.QuaternionModel Module NumberField
open Inversion Inversion.ProjectivePair.Cech IntegralRows Principal
noncomputable section
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [AddCommGroup W] [Module Dᵐᵒᵖ W]
    {σ : F →+* ℝ} (H : RightForm D W) {k : Type} [Field k] [CharP k 2]
    [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]


theorem from_origin_divisor (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (invariants : AbelianInvariants k) (laws : AbelianLaws invariants)
    (model : weierstrassModel invariants)
    (origin : ACSP.Arithmetic.Dihedral.ellipticOrigin invariants)
    (quot : separableQuotients k)
    (univ : poincareExistence k) (perfect : thetaPerfection k) :
    occurrence H σ k ∧ infiniteModels H :=
  from_cubic H sig size fix ham quot LineHom.picardGroupFunctor univ perfect
    (geometric_cubic_from_divisor invariants model origin laws.principalClosed laws
      LineHom.picardGroupFunctor univ)

theorem integral_from_origin_divisor (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (invariants : AbelianInvariants k) (laws : AbelianLaws invariants)
    (model : weierstrassModel invariants)
    (origin : ACSP.Arithmetic.Dihedral.ellipticOrigin invariants)
    (quot : separableQuotients k)
    (univ : poincareExistence k) (perfect : thetaPerfection k)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.matrixModel R (definingAction H.left)) :
    atIntegralModel H R σ k ∧ Infinite (Kernel.Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  obtain ⟨occ,inf⟩ := from_origin_divisor H sig size fix ham invariants laws model
    origin quot univ perfect
  exact ⟨occurrence.integral H R matrix occ,inf R matrix⟩

end
end ACSP.Arithmetic.TheoremA


