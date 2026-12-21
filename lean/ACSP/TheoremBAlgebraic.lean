import ACSP.AlgebraicTransfer
import ACSP.TheoremBOddTypes
import ACSP.TheoremBTypes

/-! # Theorem B with algebra splittings at the good places -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]


open Module

open LocalGroups FiniteIsometries RealIsometries QuadraticForms IntegralRows
open scoped TensorProduct Classical
variable [IsTotallyReal F]
    {W : Type} [AddCommGroup W] [Module Dᵐᵒᵖ W] {σ : F →+* ℝ}
    (H : RightForm D W) (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (dim : finrank F D = 4) (real : RealDivision F D)


open Principal
namespace TheoremB
local notation "Q" => ScalarFixed.coordinates fix dim
local notation "law" => PositiveNorms.model (reduced_norm F) (fix.definite dim real) σ
local instance : Fact (∀ r : F, r ^ 2 ≠ (Q).a + 0*r) := (Q).field_condition
set_option maxHeartbeats 7200000

include sig size in
theorem odd_algebraic
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : AffineGroup.matrixModel R (definingAction H.left))
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D))
    (central : centralityC F) (mp : metaplecticC F) (surface : surfaces F)
    (transfer : AlgebraicTransfer (fix.ramified dim v odd division) law) :
    conclusion R := by
  exact odd_inertial_types H sig size fix dim real R model v odd division central mp surface
    transfer.inertial

def oddAlgebraic (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D), B.definite →
    ∀ (r : RamifiedPrime B) (norm : B.NormTheorem), AlgebraicTransfer r norm

omit [IsTotallyReal F] in
theorem oddAlgebraic.types (h : oddAlgebraic F) : oddTypes F := by
  intro D _ _ _ B hd r law'
  exact (h B hd r law').inertial

theorem algebraic_types (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (planes : centralityC F) (mpC : metaplecticC F) (surface : surfaces F)
    (odd : oddAlgebraic F) (two : twoTypes F) (central : centralityF4 σ)
    (mp : metaplecticF4 σ) : conclusion R :=
  complex_types R form planes mpC surface odd.types two central mp

end TheoremB
end
end ACSP.Arithmetic
