import ACSP.GeometricConstituent
import ACSP.TheoremBRightForm

/-! # Theorem B for the lattice stabilizer with geometric Frobenius -/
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
theorem odd_geometric_lattice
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
    (transfer : GeometricTransfer (fix.ramified dim v odd division) law)
    {T : Type} [Fintype T] [DecidableEq T] (b : W ≃+ (T → ℚ)) :
    let C := (Principal.projection (latticeRepresentation H.left b)).ker
    Nonempty (Kernel.Ab C ≃ₜ+ ZMod 2) ∧ Finite (Kernel.Ab C) := by
  intro C
  apply lattice_order_two
  intro Δ S _ _ _ j A Y hY
  exact odd_right_form H sig size fix dim real a v odd division sign ambient plane mp
    spectral ball art tower van transfer.arithmetic Y hY

include sig size in
theorem quaternionic_geometric_lattice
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
    (transfer : Nonempty (RamifiedPrime (Q)) → ∃ r : RamifiedPrime (Q), GeometricTransfer r law)
    (other : (Q).splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (NoZeroDivisors (v.adicCompletion F ⊗[F] D) ↔ Odd (localDegree v)) →
        ParitySchemeTraces (d ∘ Sum.inl) places v two)
    {T : Type} [Fintype T] [DecidableEq T] (b : W ≃+ (T → ℚ)) :
    let C := (Principal.projection (latticeRepresentation H.left b)).ker
    Nonempty (Kernel.Ab C ≃ₜ+ ZMod 2) ∧ Finite (Kernel.Ab C) := by
  intro C
  apply lattice_order_two
  intro Δ S _ _ _ j A Y hY
  refine quaternionic_right_form H sig size fix dim real a nh sign ambient plane binary mp
    spectral ball art tower van ?_ other Y hY
  intro h
  obtain ⟨r,u⟩ := transfer h
  exact ⟨r,u.arithmetic⟩

end
end ACSP.Arithmetic
