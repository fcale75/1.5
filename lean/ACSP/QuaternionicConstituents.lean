import ACSP.ParityLocalLattice
import ACSP.QuaternionicFiniteBetti

/-! # Theorem B with comparison for individual automorphic representations -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles


def ParityConstituentComparison (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ (ι : PadicAlgCl 2 ≃+* ℂ) (b : ℕ), ∀ A : AuxiliaryPrimes B 2, b < A.t →
    splitNewvectors d J A ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.LocalComparison J d (eligible d A)
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction ι (AtOdd.LocalLattices v)) ∧
    (∀ dv : B.divisionAt v, AtOdd.LocalComparison J d (eligible d A)
      (DivisionReduction.atReduction J dv two) AtOdd.reduction ι TwoLines.Period.steinberg)

theorem ParityConstituentComparison.semistable {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (hd : B.definite) (law : B.NormTheorem) (h : ParityConstituentComparison d J v two) :
    ParitySemistableComparison d J v two := by
  obtain ⟨ι,b,forms⟩ := h
  refine ⟨b,fun A gt => ?_⟩
  obtain ⟨nv,spl,ram⟩ := forms A gt
  have cof := AtOdd.eligible_cofinite d A
  exact ⟨nv,fun ns => AtOdd.LocalComparison.split J d _ _ _ ι hd law cof ns (spl ns),
    fun dv => AtOdd.LocalComparison.division J d _ _ ι hd law cof dv two (ram dv)⟩

end FiniteIsometries
end
end ACSP.Arithmetic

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
theorem quaternionic_constituents
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (surface : Picard.WildBettiSurface B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ)
        (π : order (PadicAlgCl 2) →+* AlgebraicClosure (ZMod 2)),
        LocalGroups.ResidualDepthAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
          r.completion.model (Z₁).points ι π)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityConstituentComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  exact quaternionic_betti_depth sig dim hd nonHamilton ambient plane binary surface ramified
    (fun away v two wrong => (other away v two wrong).semistable hd
      (PositiveNorms.model norms hd σ)) mp

end
end ACSP.Arithmetic
