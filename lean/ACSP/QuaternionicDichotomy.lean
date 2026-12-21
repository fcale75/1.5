import ACSP.TheoremAIntegral
import ACSP.TheoremBTypes

/-! # Detecting Hamilton's algebra by the abelianized congruence kernel -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain
open Kernel HamiltonSplit Inversion.ProjectivePair.Cech IntegralRows Principal
open scoped Quaternion Matrix Classical
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
set_option maxHeartbeats 5800000

open TheoremB
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [AddCommGroup W] [Module Dᵐᵒᵖ W]
    {σ : F →+* ℝ} {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

theorem quaternionic_abelianization (H : RightForm D W) (sig : H.signature σ)
    (size : 3 ≤ finrank Dᵐᵒᵖ W) (fix : ScalarFixed F D)
    (dim : finrank F D = 4) (real : RealDivision F D)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : AffineGroup.matrixModel R (definingAction H.left))
    (geometry : CubicTheorems k) (planes : centralityC F) (mp : metaplecticC F)
    (surface : surfaces F) (odd : oddTypes F) (two : twoTypes F) :
    (Hamilton F D ↔ Infinite (Ab (AffineGroup.congruenceKernel R))) ∧
    (¬ Hamilton F D ↔ conclusion R) ∧
    (Hamilton F D → TheoremA.atIntegralModel H R σ k) := by
  have pos := fun ham => TheoremA.affine H R sig size fix ham geometry model
  have neg := quaternionic_types planes mp surface odd H sig size fix dim real R model two
  have exclude (a : Hamilton F D) (b : conclusion R) : False :=
    (pos a).2.1.not_finite b.2
  refine ⟨⟨fun a => (pos a).2.1,?_⟩,⟨neg,fun b a => exclude a b⟩,fun a => (pos a).1⟩
  intro inf
  by_contra nh
  exact inf.not_finite (neg nh).2

end
end ACSP.Arithmetic
