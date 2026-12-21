import ACSP.QuaternionicDoubleLaws

/-! # Theorem B with the lower bound deduced from local laws -/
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
theorem odd_local_laws
    (r : RamifiedPrime B)
    (ambient : CentralityWithPair B (sig.diagonal m) σ)
    (plane : CentralityWithPair B (sig.diagonal m ∘ Sum.inl) σ)
    (surface : Picard.FiniteHeckeSurface B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.ResidualOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (higher : ∀ᶠ v in cofinite, AtOdd.degreeOne v → TrivialAbAway ((T).diagonal u) v)
    (laws : QuaternionicLaws B (sig.diagonal m)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have compat : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units := LocalGroups.ResidualOnFactors.compatibility
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
      ((FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd) forms
  let norm := PositiveNorms.model norms hd σ
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have pFinite := orbits_with_pair B (sig.diagonal m ∘ Sum.inl) σ norm (i := 0) (j := 1) neg pos plane
  have split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) :=
    unbounded_of_eventual B ⟨0,fun _ _ _ _ y => pFinite y.prime⟩
  obtain ⟨t,ht,_,_,x,_⟩ := split.one 3
  have aFinite := orbits_with_pair B (sig.diagonal m) σ norm
    (i := Sum.inl 0) (j := Sum.inl 1) neg pos ambient x.prime
  refine quaternionic_order_laws sig dim hd U cp ?_ higher laws
  exact odd_orbit_prime sig dim hd r x (pFinite r.v) split surface.full.fixed ι compat U cp aFinite


set_option maxHeartbeats 2300000 in
theorem quaternionic_local_laws
    (nonHamilton : ¬ Hamilton F D)
    (central : QuaternionicCentrality B σ)
    (surface : Picard.FiniteHeckeSurface B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        LocalGroups.ResidualOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
          (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityResidualComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (higher : ∀ᶠ v in cofinite, AtOdd.degreeOne v → TrivialAbAway ((T).diagonal u) v)
    (laws : QuaternionicLaws B (sig.diagonal m)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    let norm := PositiveNorms.model norms hd σ
    let d := sig.diagonal m ∘ Sum.inl
    have neg : σ (d 0).val < 0 := sig.2.1
    have pos : 0 < σ (d 1).val := by
      change 0 < σ 1
      rw [map_one]
      exact zero_lt_one
    have plane := central_with_pair norm (i := 0) (j := 1) neg pos (central d)
    have binary := binary_centrality (d := d) norm neg pos (central (firstTwo d))
    have split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) :=
      unbounded_of_eventual B ⟨0,fun _ _ _ _ y => (plane y.prime).orbits⟩
    obtain ⟨t,ht,_,_,x,_⟩ := split.one 3
    have ambient := orbits_with_pair B (sig.diagonal m) σ norm
      (i := Sum.inl 0) (j := Sum.inl 1) neg pos (central _) x.prime
    have comp := ParityResidualComparison.localComparison (other away v two wrong)
    have fac := ParityLocalComparison.factors hd norm comp
    have tr := ParityFactorForms.trace hd norm fac
    refine quaternionic_order_laws sig dim hd U cp ?_ higher laws
    exact parity_orbit_prime sig dim hd two wrong x plane binary surface.full
      tr.local_forms U cp ambient
  obtain ⟨r,ι,forms⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  exact odd_local_laws sig dim hd r (central _) (central _) surface ι forms U cp higher laws

end
end ACSP.Arithmetic


