import ACSP.TheoremBBall
import ACSP.ParitySatake

/-! # Theorem B with comparisons at one place at a time -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

open Module


open LocalGroups

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical

local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)
variable [IsTotallyReal F]

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_satake_at_two
    {v : Balls.Place F} {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (wrong : ¬ (B.divisionAt v ↔ Odd (localDegree v)))
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ (Units.mk0 a sig.nonzero))
    (surface : ball.compared spectral.spectrum)
    (forms : ParitySatake (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  apply (Principal.model_order_two_iff _).mpr
  have dual := (Affine.metaplectic_iff_order (I := Fin 3 ⊕ Fin m) (sig.diagonal m) B.a B.b).mpr mp
  have sep := (ball.surface surface).infinite.analytic.separation sig.2.1 sig.other
  let law := PositiveNorms.model norms hd σ
  exact (quaternionic_separated_at_two sig dim hd ambient plane binary sep wrong
    ((forms.constituents hd law).semistable hd law) dual).1

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_satake
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ (Units.mk0 a sig.nonzero))
    (surface : ball.compared spectral.spectrum)
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B, WildTransfer r (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParitySatake (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    exact quaternionic_satake_at_two sig dim hd wrong ambient plane (binary away)
      spectral ball surface (other away v two wrong) mp
  obtain ⟨r,forms⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  exact odd_wild sig dim hd r ambient plane mp spectral.spectrum
    (ball.surface surface).infinite forms

end
end ACSP.Arithmetic
