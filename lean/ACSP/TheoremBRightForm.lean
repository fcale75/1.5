import ACSP.RightQuaternionCoordinates
import ACSP.TheoremBTranslations

/-! # Theorem B for a right Hermitian form on an arbitrary quaternion algebra

Ramification is tested on the tensor product. The coordinates used for the
external results are constructed from the given algebra and its involution.
The conclusion concerns the original linear action on the right space. -/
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

variable (a : Fˣ)
local notation "Q" => ScalarFixed.coordinates fix dim
local notation "d" => oneNegative a (finrank Dᵐᵒᵖ W - 3)
local notation "law" => PositiveNorms.model (reduced_norm F) (fix.definite dim real) σ
local notation "places" => FiniteQuaternions.algebras (Q) (law) (FiniteQuaternions.ordinary (Q))
local instance : Fact (∀ r : F, r ^ 2 ≠ (Q).a + 0*r) := (Q).field_condition
set_option maxHeartbeats 5400000

include sig size in
theorem odd_right_form
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D))
    (sign : singleNegative σ a)
    (ambient : Affine.centrality d (Q).a (Q).b σ)
    (plane : Affine.centrality (d ∘ Sum.inl) (Q).a (Q).b σ)
    (mp : Affine.restrictionOrder d (Q).a (Q).b)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates (Q).a σ a)
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ)
    (tower : ball.AlgebraicTower)
    (van : Picard.PELGeometricVanishing (Q).a σ a
      spectral.spectrum (tower.groups art))
    (transfer : WildTransfer (fix.ramified dim v odd division) law) :
    Principal.ActionOrderTwo (definingAction H.left) := by
  have : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap F Dᵐᵒᵖ).injective).mp inferInstance
  intro Δ S _ _ _ j A Y hY
  obtain ⟨b,h⟩ := H.coordinates sig size fix dim real
  exact odd_translations h sign (fix.definite dim real) (fix.ramified dim v odd division)
    ambient plane mp spectral ball art tower van (transfer.translations (fix.definite dim real)) Y hY

include sig size in
theorem quaternionic_right_form
    (nh : ¬ Hamilton F D)
    (sign : singleNegative σ a)
    (ambient : Affine.centrality d (Q).a (Q).b σ)
    (plane : Affine.centrality (d ∘ Sum.inl) (Q).a (Q).b σ)
    (binary : (Q).splitAway → Affine.centrality (firstTwo (d ∘ Sum.inl)) (Q).a (Q).b σ)
    (mp : Affine.restrictionOrder d (Q).a (Q).b)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates (Q).a σ a)
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ)
    (tower : ball.AlgebraicTower)
    (van : Picard.PELGeometricVanishing (Q).a σ a
      spectral.spectrum (tower.groups art))
    (transfer : Nonempty (RamifiedPrime (Q)) → ∃ r : RamifiedPrime (Q), WildTransfer r law)
    (other : (Q).splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (NoZeroDivisors (v.adicCompletion F ⊗[F] D) ↔ Odd (localDegree v)) →
        ParitySchemeTraces (d ∘ Sum.inl) places v two) :
    Principal.ActionOrderTwo (definingAction H.left) := by
  have : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap F Dᵐᵒᵖ).injective).mp inferInstance
  intro Δ S _ _ _ j A Y hY
  obtain ⟨b,h⟩ := H.coordinates sig size fix dim real
  refine quaternionic_translations h sign (fix.definite dim real) (fix.nonHamilton dim nh)
    ambient plane binary spectral ball art tower van ?_ ?_ mp Y hY
  · intro existsOdd
    obtain ⟨r,u⟩ := transfer existsOdd
    exact ⟨r,u.translations (fix.definite dim real)⟩
  intro away v two wrong
  exact other away v two (fun e => wrong (((fix.exists_model dim).some.divisionAt_iff_tensor v).trans e))

end
end ACSP.Arithmetic
