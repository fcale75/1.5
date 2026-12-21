import ACSP.BinaryAbelianInversion

/-! # Theorem B with hypotheses on abelianizations after inversion -/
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


set_option maxHeartbeats 2600000 in
include dim in
theorem quaternionic_abelian_prime
    (nonHamilton : ¬ Hamilton F D)
    (plane : ∀ᶠ w in cofinite, FiniteAbAway ((S).diagonal s) w)
    (binary : B.splitAway → ∀ᶠ w in cofinite,
      FiniteAbAway (FiniteIsometries.diagonal B (firstTwo (sig.diagonal m ∘ Sum.inl))) w)
    (surface : Picard.FiniteHeckeSurface B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        FiniteAbAway ((S).diagonal s) r.v ∧
        LocalGroups.ResidualOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
          (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityResidualComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (ambient : FiniteOrbitsAway ((T).diagonal u) x.prime) :
    PrimeInvariance ((T).diagonal u) U := by
  let norm := PositiveNorms.model norms hd σ
  let d := sig.diagonal m ∘ Sum.inl
  have neg : σ (d 0).val < 0 := sig.2.1
  have pos : 0 < σ (d 1).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have dense := strong_indefinite (d := d) (i := 0) (j := 1) norm neg pos
  have orb (w : Balls.Place F) (h : FiniteAbAway ((S).diagonal s) w) :
      FiniteOrbitsAway ((S).diagonal s) w :=
    (h.abelian dense.dense (no_finite_images B d norm)).orbits
  refine quaternionic_cofinite_prime sig dim hd nonHamilton x surface.full
    (plane.mono orb) ?_ ?_ U cp ambient
  · intro existsR
    obtain ⟨r,ι,div,forms⟩ := ramified existsR
    have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
    exact ⟨r,ι,orb _ div,LocalGroups.ResidualOnFactors.compatibility
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
      ((FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd) forms⟩
  intro away
  constructor
  · have pair := strong_indefinite (d := firstTwo d) (i := 0) (j := 1) norm neg pos
    filter_upwards [binary away] with w hw
    exact stabilizer_orbits norm pair.dense ((S).finite_ab_stabilizer s pair.dense w hw)
  intro v two wrong
  have comp := ParityResidualComparison.localComparison (other away v two wrong)
  have fac := ParityLocalComparison.factors hd norm comp
  exact (ParityFactorForms.trace hd norm fac).local_forms

set_option maxHeartbeats 1700000 in
theorem quaternionic_abelian_acsp
    (nonHamilton : ¬ Hamilton F D)
    (plane : ∀ᶠ w in cofinite, FiniteAbAway ((S).diagonal s) w)
    (binary : B.splitAway → ∀ᶠ w in cofinite,
      FiniteAbAway (FiniteIsometries.diagonal B (firstTwo (sig.diagonal m ∘ Sum.inl))) w)
    (surface : Picard.FiniteHeckeSurface B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        FiniteAbAway ((S).diagonal s) r.v ∧
        LocalGroups.ResidualOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
          (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityResidualComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t]) (odd : t ≠ 2)
    (ambient : FiniteAbAway ((T).diagonal u) x.prime) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have dense := strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have orbits := (ambient.abelian dense.dense (no_finite_images B (sig.diagonal m) norm)).orbits
  have h := quaternionic_abelian_prime sig dim hd nonHamilton plane binary surface
    ramified other U cp x orbits
  have := second B (sig.diagonal m) U cp
  have := h.finite_at_split cp odd ((T).chart x) ambient
  let e := abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some
  exact Finite.of_injective e e.injective

set_option maxHeartbeats 1800000 in
theorem quaternionic_abelian_order
    (nonHamilton : ¬ Hamilton F D)
    (plane : ∀ᶠ w in cofinite, FiniteAbAway ((S).diagonal s) w)
    (binary : B.splitAway → ∀ᶠ w in cofinite,
      FiniteAbAway (FiniteIsometries.diagonal B (firstTwo (sig.diagonal m ∘ Sum.inl))) w)
    (surface : Picard.FiniteHeckeSurface B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        FiniteAbAway ((S).diagonal s) r.v ∧
        LocalGroups.ResidualOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
          (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityResidualComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (places : TwoSplitPlaces B (sig.diagonal m))
    (laws : QuaternionicLaws B (sig.diagonal m)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have h := two_place_dichotomy B (sig.diagonal m) U cp places
    (fun _ _ x => quaternionic_abelian_prime sig dim hd nonHamilton plane binary surface
      ramified other U cp x)
    (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm
  exact ⟨h.iso.mpr (quaternionic_double_laws sig hd laws),h.finite⟩

end
end ACSP.Arithmetic
