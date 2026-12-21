import ACSP.HamiltonIntegralModels
import ACSP.OddFromDepthTransfer

/-! # Theorem B for the quaternionic group in any integral matrix model

The reference coordinates on the original Hermitian space use an
orthogonal basis. The result applies to models related to those
coordinates by rational polynomials in both directions. -/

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

set_option maxHeartbeats 4200000 in
include dim in
theorem odd_integral_models
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (surface : Picard.WildTraceSurface B.a σ (Units.mk0 a sig.nonzero))
    {dataSet : Set (LocalGroups.HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (transfer : LocalGroups.depthTransferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
        (FiniteQuaternions.ordinary B)).points dataSet)
    (good : LocalGroups.goodAttachment dataSet ι)
    (localMatch : LocalGroups.wildCompatibility dataSet ι)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  apply (Principal.model_order_two_iff _).mpr
  exact (odd_from_depth_transfer sig dim hd r ambient plane surface transfer good localMatch mp).1

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_integral_models
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (surface : Picard.WildTraceSurface B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (family : Set (LocalGroups.HeckeDataAt r.v)) (ι : PadicAlgCl 2 ≃+* ℂ),
        LocalGroups.depthTransferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
          r.completion.model (Z₁).points family ∧
        LocalGroups.goodAttachment family ι ∧ LocalGroups.wildCompatibility family ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParitySemistableComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    apply (Principal.model_order_two_iff _).mpr
    exact (quaternionic_traces_at_two sig dim hd ambient plane (binary away) surface wrong
      (other away v two wrong) mp).1
  obtain ⟨r,family,ι,transfer,good,localMatch⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  exact odd_integral_models sig dim hd r ambient plane surface transfer good localMatch mp

end
end ACSP.Arithmetic




