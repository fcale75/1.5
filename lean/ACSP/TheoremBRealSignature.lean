import ACSP.TheoremBFiniteTraceTests
import ACSP.PrescribedNegativeValue
import ACSP.QuaternionActionModel

/-! # Theorem B for the original Hermitian space

At the distinguished embedding assume one negative quaternionic direction,
and at all other embeddings assume definiteness. The coefficient a for
the arithmetic inputs can be chosen in advance, independently of the form.
The conclusion uses only the defining rational action on W. -/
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


open LocalGroups RealIsometries QuadraticForms

variable {W : Type} [AddCommGroup W] [Module D W]
    {H : Form D W} {σ : F →+* ℝ} {a : Fˣ} {m : ℕ} [CharZero D]
    {b : W ≃ₗ[D] ((Fin 3 ⊕ Fin m) → D)}
    (real : RealSignature B b H σ) (sign : singleNegative σ a)
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical

local notation "d" => oneNegative a m
variable [IsTotallyReal F]

set_option maxHeartbeats 6000000 in
include real sign in
theorem odd_real_signature
    (r : RamifiedPrime B)
    (ambient : Affine.centrality d B.a B.b σ)
    (plane : Affine.centrality (d ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder d B.a B.b)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ a)
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ)
    (tower : ball.AlgebraicTower)
    (van : Picard.PELGeometricVanishing B.a σ a
      spectral.spectrum (tower.groups art))
    (tests : FiniteWildTests r (PositiveNorms.model norms hd σ)) :
    Principal.ActionOrderTwo (definingAction H) := by
  obtain ⟨c,nc,rfl⟩ : ∃ (c : F) (nc : c ≠ 0), Units.mk0 c nc = a :=
    ⟨a.val,a.ne_zero,Units.ext rfl⟩
  let _ : FiniteDimensional D W := Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective
  have dim : 3 + m = finrank D W := by rw [b.finrank_eq,finrank_pi_fintype]; simp
  let law := PositiveNorms.model norms hd σ
  obtain ⟨e,sig⟩ := real.prescribed hd law sign
  apply (signature_model sig law dim).order_two
  obtain ⟨φ,ι,good,wild,depth⟩ := tests
  exact odd_finite_trace_tests sig dim hd r ambient plane mp spectral ball art tower van
    φ ι good wild depth

set_option maxHeartbeats 6000000 in
include real sign in
theorem quaternionic_real_signature
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality d B.a B.b σ)
    (plane : Affine.centrality (d ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (d ∘ Sum.inl)) B.a B.b σ)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ a)
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ)
    (tower : ball.AlgebraicTower)
    (van : Picard.PELGeometricVanishing B.a σ a
      spectral.spectrum (tower.groups art))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B, FiniteWildTests r (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParitySchemeTraces (d ∘ Sum.inl) Z₁ v two)
    (mp : Affine.restrictionOrder d B.a B.b) :
    Principal.ActionOrderTwo (definingAction H) := by
  obtain ⟨c,nc,rfl⟩ : ∃ (c : F) (nc : c ≠ 0), Units.mk0 c nc = a :=
    ⟨a.val,a.ne_zero,Units.ext rfl⟩
  let _ : FiniteDimensional D W := Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective
  have dim : 3 + m = finrank D W := by rw [b.finrank_eq,finrank_pi_fintype]; simp
  let law := PositiveNorms.model norms hd σ
  obtain ⟨e,sig⟩ := real.prescribed hd law sign
  apply (signature_model sig law dim).order_two
  exact quaternionic_finite_trace_tests sig dim hd nonHamilton ambient plane binary spectral
    ball art tower van ramified other mp

end
end ACSP.Arithmetic
