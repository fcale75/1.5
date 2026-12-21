import ACSP.CofiniteOrbitInvariance
import ACSP.ParityLocalForms
import ACSP.FullShimura

/-! # Theorem B with finite exceptional sets after inversion

In the absence of odd ramification, the plane and its stabilizer may
each have an arbitrary finite exceptional set. At an odd ramified place
we need a separate hypothesis on the plane but none on the stabilizer.
-/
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


set_option maxHeartbeats 1900000 in
include dim in
theorem quaternionic_cofinite_prime
    (nonHamilton : ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (surface : Picard.FullShimura B.a σ (Units.mk0 a sig.nonzero))
    (plane : ∀ᶠ w in cofinite, FiniteOrbitsAway ((S).diagonal s) w)
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        FiniteOrbitsAway ((S).diagonal s) r.v ∧
        LocalGroups.TensorCompatibility (Z₁).points ι
          (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (other : B.splitAway →
      (∀ᶠ w in cofinite, FiniteOrbitsInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) w) ∧
      ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityLocalForms (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (ambient : FiniteOrbitsAway ((T).diagonal u) x.prime) :
    PrimeInvariance ((T).diagonal u) U := by
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    obtain ⟨smaller,allForms⟩ := other away
    have forms := allForms v two wrong
    let norm := PositiveNorms.model norms hd σ
    have parameters := forms.parameters σ hd norm wrong
    have sep : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero) :=
      surface.fixed.betti.localization.toral.separation sig.2.1 sig.other
    have van := (sep.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
    have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
      (van.for_form hd sig norm dim)
    exact cofinite_orbit_invariance sig norm dim hd two wrong x ambient plane smaller
      (parameters.forms hd norm) surf U cp
  obtain ⟨r,ι,div,forms⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  obtain ⟨b,hb⟩ := cofinite_above (B := B) plane
  have split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) :=
    unbounded_of_eventual B ⟨b,fun t _ gt _ => hb t gt⟩
  exact odd_orbit_prime sig dim hd r x div split surface.fixed ι forms U cp ambient

set_option maxHeartbeats 1900000 in
theorem quaternionic_cofinite_finite
    (nonHamilton : ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (surface : Picard.FullShimura B.a σ (Units.mk0 a sig.nonzero))
    (plane : ∀ᶠ w in cofinite, FiniteAbAway ((S).diagonal s) w)
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        FiniteAbAway ((S).diagonal s) r.v ∧
        LocalGroups.TensorCompatibility (Z₁).points ι
          (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (other : B.splitAway →
      (∀ᶠ w in cofinite, FiniteAbInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) w) ∧
      ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityLocalForms (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (odd : t ≠ 2) (ambient : FiniteAbAway ((T).diagonal u) x.prime) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have : SecondCountableTopology (N).H := second B (sig.diagonal m) U cp
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ambientDense := strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have orbits := (ambient.abelian ambientDense.dense (no_finite_images B (sig.diagonal m) norm)).orbits
  have dense := strong_indefinite (d := sig.diagonal m ∘ Sum.inl)
    (i := 0) (j := 1) norm neg pos
  have pair := strong_indefinite (d := firstTwo (sig.diagonal m ∘ Sum.inl))
    (i := 0) (j := 1) norm neg pos
  have orb (v : Balls.Place F) (h : FiniteAbAway ((S).diagonal s) v) :
      FiniteOrbitsAway ((S).diagonal s) v :=
    (h.abelian dense.dense (no_finite_images B (sig.diagonal m ∘ Sum.inl) norm)).orbits
  have h := quaternionic_cofinite_prime sig dim hd nonHamilton x surface
    (plane.mono orb) (fun h => by
      obtain ⟨r,ι,div,f⟩ := ramified h
      exact ⟨r,ι,orb _ div,f⟩)
    (fun h => by
      obtain ⟨small,f⟩ := other h
      refine ⟨?_,f⟩
      filter_upwards [small] with v hv
      exact stabilizer_orbits norm pair.dense hv)
    U cp orbits
  have : Finite (Ab (congruence ((T).diagonal u) U cp).ker) :=
    h.finite_at_split cp odd ((T).chart x) ambient
  let e := abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some
  exact Finite.of_injective e e.injective

set_option maxHeartbeats 1400000 in
theorem quaternionic_cofinite_order
    (nonHamilton : ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (surface : Picard.FullShimura B.a σ (Units.mk0 a sig.nonzero))
    (plane : ∀ᶠ w in cofinite, FiniteOrbitsAway ((S).diagonal s) w)
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        FiniteOrbitsAway ((S).diagonal s) r.v ∧
        LocalGroups.TensorCompatibility (Z₁).points ι
          (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (other : B.splitAway →
      (∀ᶠ w in cofinite, FiniteOrbitsInSubgroup ((S).diagonal s)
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
  let norm := PositiveNorms.model norms hd σ
  have : SecondCountableTopology (N).H := second B (sig.diagonal m) U cp
  have h := quaternionic_cofinite_prime sig dim hd nonHamilton x surface plane ramified other U cp ambient
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  have size := RealIsometries.metaplectic B (sig.diagonal m) sc lc pr U cp
  obtain ⟨⟨j⟩,_⟩ := h.order_two cp size
  let e := (abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some).trans j
  exact ⟨⟨e⟩,Finite.of_injective e e.injective⟩

end
end ACSP.Arithmetic


