import ACSP.OddRankIntegral
import ACSP.QuaternionicFiniteHecke

/-! # The integral congruence kernel in both quaternionic cases of Theorem B -/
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
theorem quaternionic_rank_integral
    (nonHamilton : ¬ Hamilton F D)
    (ambient : CentralityAtRankTwo B (sig.diagonal m) σ)
    (plane : CentralityAtRankTwo B (sig.diagonal m ∘ Sum.inl) σ)
    (binary : B.splitAway → CentralityAtRankTwo B (firstTwo (sig.diagonal m ∘ Sum.inl)) σ)
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        LocalGroups.GaloisOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
          (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityNewvectorComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    :
    (Finite (MeasurableMeta ((T).diagonal u)) → Finite (Ab C₀)) ∧
    (Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F) →
      Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀)) := by
  apply integral_of_rank_invariance sig hd
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    let norm := PositiveNorms.model norms hd σ
    let d := sig.diagonal m ∘ Sum.inl
    have neg : σ (d 0).val < 0 := sig.2.1
    have pos : 0 < σ (d 1).val := by
      change 0 < σ 1
      rw [map_one]
      exact zero_lt_one
    have p := central_at_finite_place B d σ norm (i := 0) (j := 1) neg pos plane
    have smaller := binary_centrality (d := d) norm neg pos
      (CentralityAtRankTwo.pairs B _ σ (binary away))
    have split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) :=
      unbounded_of_eventual B ⟨0,fun _ _ _ _ y => (p y.prime).orbits⟩
    obtain ⟨t,ht,_,_,x,_⟩ := split.one 3
    have big := central_at_finite_place B (sig.diagonal m) σ norm
      (i := Sum.inl 0) (j := Sum.inl 1) neg pos ambient x.prime
    have comp := ParityNewvectorComparison.localComparison (other away v two wrong)
    have fac := ParityLocalComparison.factors hd norm comp
    have tr := ParityFactorForms.trace hd norm fac
    have localForms : ParityLocalForms d Z₁ v two := tr.local_forms
    have parameters := localForms.parameters σ hd norm wrong
    have sep := surface.betti.separation sig.2.1 sig.other
    have van := (sep.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
    have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
      (van.for_form hd sig norm dim)
    exact split_orbit_invariance sig norm dim hd two wrong x big.orbits p smaller
      (parameters.forms hd norm) surf (box).level (box).level_compact
  obtain ⟨r,ι,forms⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  exact odd_rank_invariance sig dim hd r ambient plane surface ι forms (box).level (box).level_compact

end
end ACSP.Arithmetic

