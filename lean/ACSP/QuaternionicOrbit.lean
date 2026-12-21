import ACSP.ParityOrbitOrder

/-! # The non-Hamilton quaternionic case of Theorem B

An odd ramified place takes priority. When all odd places split,
the classification of quaternion algebras supplies the required
discrepancy at a place above two. -/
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


set_option maxHeartbeats 1100000 in
theorem quaternionic_orbit_finite
    (nonHamilton : ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (surface : Picard.FullShimura B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        FiniteOrbitsAway ((S).diagonal s) r.v ∧
        UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) ∧
        LocalGroups.TensorCompatibility (Z₁).points ι
          (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (other : B.splitAway →
      (∀ w, CentralAway ((S).diagonal s) w) ∧
      (∀ w, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) w) ∧
      ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityLocalForms (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (odd : t ≠ 2) (ambient : FiniteAbAway ((T).diagonal u) x.prime) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    obtain ⟨plane,smaller,forms⟩ := other away
    exact parity_orbit_finite sig dim hd two wrong x plane smaller surface (forms v two wrong)
      U cp odd ambient
  obtain ⟨r,ι,div,split,forms⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  exact odd_orbit_finite sig dim hd r x div split surface.fixed ι forms U cp odd ambient

set_option maxHeartbeats 1100000 in
theorem quaternionic_orbit_order
    (nonHamilton : ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (surface : Picard.FullShimura B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        FiniteOrbitsAway ((S).diagonal s) r.v ∧
        UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) ∧
        LocalGroups.TensorCompatibility (Z₁).points ι
          (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (other : B.splitAway →
      (∀ w, CentralAway ((S).diagonal s) w) ∧
      (∀ w, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) w) ∧
      ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityLocalForms (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (ambient : FiniteOrbitsAway ((T).diagonal u) x.prime)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    obtain ⟨plane,smaller,forms⟩ := other away
    exact parity_orbit_order sig dim hd two wrong x plane smaller surface (forms v two wrong)
      U cp ambient pr
  obtain ⟨r,ι,div,split,forms⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  exact odd_orbit_order sig dim hd r x div split surface.fixed ι forms U cp ambient pr

end
end ACSP.Arithmetic
