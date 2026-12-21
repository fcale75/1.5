import ACSP.OddPlaceInputs
import ACSP.TheoremBParityHilbert

/-! # Theorem B with the geometric Frobenius convention at every odd place -/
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


open scoped Cayley.Octonion
set_option maxHeartbeats 7500000
local notation "law" => PositiveNorms.model (reduced_norm F) (fix.definite dim real) σ


include sig size in
theorem odd_place
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : AffineGroup.matrixModel R (definingAction H.left))
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D))
    (central : arithmeticC F) (mp : allPlacesC F) (surface : spectralInputs F)
    (transfer : OddPlaceInputs (fix.ramified dim v odd division) law) :
    conclusion R :=
  odd_spectral H sig size fix dim real R model v odd division central mp surface transfer.hilbert


def oddPlaceInputs (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D), B.definite →
    ∀ (r : RamifiedPrime B) (norm : B.NormTheorem), OddPlaceInputs r norm

theorem all_places (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : spectralInputs F)
    (odd : oddPlaceInputs F) (two : parityHilbert F) (central : rankTwoCentrality σ)
    (mp : allPlacesF4 σ) : conclusion R :=
  parity_hilbert R form planes mpC surface (fun B hd r l => (odd B hd r l).hilbert) two central mp

end TheoremB
end
end ACSP.Arithmetic
