import ACSP.TheoremBExceptionalTypes

/-! # Theorem B from comparison on complex constituents -/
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
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {σ : F →+* ℝ} (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]

theorem complex_types (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (planes : centralityC F) (mpC : metaplecticC F) (surface : surfaces F)
    (odd : oddTypes F) (two : twoTypes F) (central : centralityF4 σ)
    (mp : metaplecticF4 σ) : conclusion R := by
  rcases form with ⟨D,div,star,alg,W,add,modD,H,fix,dim,real,nh,sig,size,model⟩ | ex
  · exact quaternionic_types planes mpC surface odd H sig size fix dim real R model two nh
  exact exceptional_types σ planes surface odd central mp R ex

end TheoremB
end
end ACSP.Arithmetic
