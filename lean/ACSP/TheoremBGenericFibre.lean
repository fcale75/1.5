import ACSP.GenericFibreAction
import ACSP.TheoremB

/-! # Theorem B from the generic fibre of the integral model

The comparison of the regular functions on rational points is internal.
The odd ramification argument uses only the four common inputs. -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

open Module LocalGroups FiniteIsometries RealIsometries QuadraticForms IntegralRows Principal
open scoped TensorProduct Classical Cayley.Octonion
namespace TheoremB
set_option maxHeartbeats 6500000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (h : Common F)
    {σ : F →+* ℝ} (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]

include h in
theorem odd_generic_fibre
    {D W : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup W] [Module Dᵐᵒᵖ W]
    (H : RightForm D W) (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (dim : finrank F D = 4) (real : RealDivision F D)
    (model : AffineGroup.matrixModel R (definingAction H.left))
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D)) : conclusion R :=
  odd_ramification h H sig size fix dim real R model.identifies v odd division

def quaternionicModel (σ : F →+* ℝ) (R : Type) [CommRing R] [HopfAlgebra ℤ R] : Prop :=
  ∃ (D : Type) (_ : DivisionRing D) (_ : StarRing D) (_ : Algebra F D)
    (W : Type) (_ : AddCommGroup W) (_ : Module Dᵐᵒᵖ W) (H : RightForm D W),
    ScalarFixed F D ∧ finrank F D = 4 ∧ RealDivision F D ∧ ¬ Hamilton F D ∧
    H.signature σ ∧ 3 ≤ finrank Dᵐᵒᵖ W ∧ AffineGroup.matrixModel R (definingAction H.left)

def exceptionalModel (σ : F →+* ℝ) (R : Type) [CommRing R] [HopfAlgebra ℤ R] : Prop :=
  AffineGroup.matrixModel R (LinearGroup.action (exceptionalGroup σ))

include h in
theorem generic_fibre (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (two : comparisonAtTwo F) (central : centralityF4 σ) (mp : metaplecticF4 σ) :
    conclusion R := by
  refine theoremB σ R ?_ h two central mp
  rcases form with ⟨D,div,star,alg,W,add,modD,H,fix,dim,real,nh,sig,size,model⟩ | ex
  · exact Or.inl ⟨D,div,star,alg,W,add,modD,H,fix,dim,real,nh,sig,size,model.identifies⟩
  exact Or.inr (AffineGroup.matrixModel.identifies ex)

end TheoremB
end
end ACSP.Arithmetic
