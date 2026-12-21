import ACSP.ParitySplitFactors
import ACSP.SplitConductorComparison

/-! # Conductor equality at the second split place suffices for the parity argument -/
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

def splitConductors (d : Fin 3 → Fˣ) (J : LocalAlgebras B P) (A : AuxiliaryPrimes B 2) : Prop :=
  ∀ l, ∀ r : eligible d A,
    ∃ e : PadicAlgCl 2 ≃+* ℂ, LocalGroups.SplitConductorGalois J e (firstGL d J (A.v l))
      (secondGL r.property.2.1.some d J)

def ParityConductorComparison (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    splitConductors d J A ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.SplitFactorInput J d (eligible d A)
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) AtOdd.reduction) ∧
    (∀ dv : B.divisionAt v, AtOdd.DivisionFactorInput J d (eligible d A) AtOdd.reduction dv two)

theorem ball_bound {K T : Type} [NontriviallyNormedField K] [CharZero K]
    [ProperSpace K] [TotallyDisconnectedSpace K] [Group T] (q : Balls.Local (Coeff 2) T K) :
    (q.m:K) ≠ 0 ∧ ‖(q.m:K)‖ < 1 := by
  refine ⟨Nat.cast_ne_zero.mpr (fun z => q.nonzero (by rw [z,Nat.cast_zero])),?_⟩
  have pow : Tendsto (fun n : ℕ => ‖(q.m:K)‖^n) atTop (𝓝 0) := by
    simpa only [norm_pow,norm_zero] using q.lim.norm
  have lt := tendsto_pow_atTop_nhds_zero_iff.mp pow
  rwa [abs_norm] at lt

theorem small_below (v : Pl) : ‖(below v : v.adicCompletion F)‖ < 1 := by
  have h := (FinitePlace.norm_lt_one_iff_mem F v _).mpr (below_mem v)
  change ‖algebraMap F (v.adicCompletion F)
    (algebraMap (𝓞 F) F (below v : 𝓞 F))‖ < 1 at h
  rwa [map_natCast,map_natCast] at h

set_option maxHeartbeats 380000 in
theorem ParityConductorComparison.localComparison {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (h : ParityConductorComparison d J v two) : ParityLocalComparison d J v two := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun A large => ?_⟩
  obtain ⟨split,rest⟩ := hb A large
  refine ⟨?_,rest⟩
  intro l r
  obtain ⟨e,h⟩ := split l r
  let q := secondBall r.property.2.1.some d J r.property.1
  obtain ⟨nz,lt⟩ := ball_bound q
  exact ⟨e,LocalGroups.SplitConductorGalois.factors J e (firstGL d J (A.v l))
    (secondGL r.property.2.1.some d J) (O := q.d.O) (m := q.m)
    r.property.1 (small_below r.val) q.base.integral.bounded nz lt h⟩

end FiniteIsometries
end
end ACSP.Arithmetic
