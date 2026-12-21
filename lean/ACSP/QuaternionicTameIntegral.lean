import ACSP.QuaternionicRankIntegral
import ACSP.OddTameIntegral
import ACSP.ParityGenericComparison

/-! # Quaternionic Theorem B with only the tame implication at odd ramification -/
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

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical
local notation "d₀" => sig.diagonal m
local notation "C₀" => MonoidHom.ker (Principal.projection
  (IntegralRows.representation B (Fin 3 ⊕ Fin m) (sig.diagonal m)))
local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)

variable [IsTotallyReal F]

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_tame_integral
    (nonHamilton : ¬ Hamilton F D)
    (ambient : CentralityAtRankTwo B (sig.diagonal m) σ)
    (plane : CentralityAtRankTwo B (sig.diagonal m ∘ Sum.inl) σ)
    (binary : B.splitAway → CentralityAtRankTwo B (firstTwo (sig.diagonal m ∘ Sum.inl)) σ)
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B, r.ComplexForms (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityGenericComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    :
    (Finite (MeasurableMeta ((T).diagonal u)) → Finite (Ab C₀)) ∧
    (Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F) →
      Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀)) := by
  by_cases h : Nonempty (RamifiedPrime B)
  · obtain ⟨r,forms⟩ := ramified h
    exact odd_tame_integral sig dim hd r ambient plane surface forms
  exact quaternionic_rank_integral sig dim hd nonHamilton ambient plane binary surface
    (fun r => (h r).elim) (fun away v two bad => (other away v two bad).newvectors)

end
end ACSP.Arithmetic
