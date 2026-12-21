import ACSP.TheoremBAlbert

/-! # Theorem B for a finite type affine integral model

The group is specified by its form, as in the paper. In the exceptional
case use the classification by the Albert algebra with the given real
signatures. The hypotheses on comparison, centrality and the metaplectic
kernel are explicit and independent of the integral model. -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

open Module LocalGroups FiniteIsometries RealIsometries QuadraticForms IntegralRows Principal
open scoped TensorProduct Classical
namespace TheoremB
set_option maxHeartbeats 6500000

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (σ : F →+* ℝ) (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]

def symplecticForm : Prop :=
  ∃ (D : Type) (_ : DivisionRing D) (_ : StarRing D) (_ : Algebra F D)
    (W : Type) (_ : AddCommGroup W) (_ : Module Dᵐᵒᵖ W) (H : RightForm D W),
    ScalarFixed F D ∧ finrank F D = 4 ∧ RealDivision F D ∧ ¬ Hamilton F D ∧
    H.signature σ ∧ 3 ≤ finrank Dᵐᵒᵖ W ∧ AffineGroup.identifies R (definingAction H.left)

open scoped Cayley.Octonion
def exceptionalForm : Prop :=
  AffineGroup.identifies R (LinearGroup.action (exceptionalGroup σ))

end TheoremB

open TheoremB
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem theoremB (σ : F →+* ℝ) (R : Type) [CommRing R] [HopfAlgebra ℤ R]
    [Algebra.FiniteType ℤ R] (form : symplecticForm σ R ∨ exceptionalForm σ R)
    (common : Common F) (two : comparisonAtTwo F)
    (central : centralityF4 σ) (mp : metaplecticF4 σ) :
    let C := AffineGroup.congruenceKernel R
    Nonempty (Kernel.Ab C ≃ₜ+ ZMod 2) ∧ Finite (Kernel.Ab C) := by
  rcases form with ⟨D,div,star,alg,W,add,modD,H,fix,dim,real,nh,sig,size,reg⟩ | ex
  · exact TheoremB.quaternionic common H sig size fix dim real R reg two nh
  exact TheoremB.exceptional σ common central mp R ex

end
end ACSP.Arithmetic
