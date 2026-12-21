import ACSP.GaloisOnFactors
import ACSP.QuaternionicParameterOrder

/-! # Theorem B from comparisons on the local tensor factors -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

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


set_option maxHeartbeats 2400000 in
theorem odd_factor_order
    (r : RamifiedPrime B)
    (ambient : CentralityWithPair B (sig.diagonal m) σ)
    (plane : CentralityWithPair B (sig.diagonal m ∘ Sum.inl) σ)
    (P : Picard.Correspondences F)
    (surface : Picard.SurfaceVanishingFor B.a σ P (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.GaloisOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  exact odd_parameter_order sig dim hd r ambient plane P surface ι
    (LocalGroups.GaloisOnFactors.trace
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
      ((FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd) forms) U cp pr

set_option maxHeartbeats 2300000 in
theorem quaternionic_factor_order
    (nonHamilton : ¬ Hamilton F D)
    (central : QuaternionicCentrality B σ)
    (P : Picard.Correspondences F)
    (surface : Picard.SurfaceVanishingFor B.a σ P (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        LocalGroups.GaloisOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
          (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityTraceForms (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  refine quaternionic_parameter_order sig dim hd nonHamilton central P surface ?_ other U cp pr
  intro h
  obtain ⟨r,ι,forms⟩ := ramified h
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  exact ⟨r,ι,LocalGroups.GaloisOnFactors.trace
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
      ((FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd) forms⟩

end
end ACSP.Arithmetic
