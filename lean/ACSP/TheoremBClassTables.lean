import ACSP.RamifiedClassTables

/-! # Theorem B with congruences between Hecke eigenvalues on definite class sets -/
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

open LocalGroups RealIsometries QuadraticForms
section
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
theorem odd_projective_invariance
    (r : RamifiedPrime B)
    (ambient : CentralityAtRankTwo B (sig.diagonal m) σ)
    (plane : CentralityAtRankTwo B (sig.diagonal m ∘ Sum.inl) σ)
    (surface : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.TraceProjectiveGalois (Z₁).points r.divisionPlace)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    PrimeInvariance ((T).diagonal u) U := by
  let norm := PositiveNorms.model norms hd σ
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have c := central_at_finite_place B (sig.diagonal m ∘ Sum.inl) σ norm
    (i := 0) (j := 1) neg pos plane
  have split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) :=
    unbounded_of_eventual B ⟨0,fun _ _ _ _ y => (c y.prime).orbits⟩
  obtain ⟨t,ht,_,_,x,_⟩ := split.one 3
  have big := central_at_finite_place B (sig.diagonal m) σ norm
    (i := Sum.inl 0) (j := Sum.inl 1) neg pos ambient x.prime
  have moving : PlaneCoordinates.OddMoving r.model Z₁ ((S).actions s) ((S).plane_standard s) :=
    PlaneCoordinates.trace_cuspidal hd norm forms
  have van := (surface.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    (van.for_form hd sig norm dim)
  exact odd_orbit_invariance sig norm dim hd r x big.orbits (c r.v).orbits split moving.forms surf U cp

end

variable {W : Type} [AddCommGroup W] [Module D W]
    {H : Form D W} {σ : F →+* ℝ} {a : Fˣ} {m : ℕ} [CharZero D]
    {b : W ≃ₗ[D] ((Fin 3 ⊕ Fin m) → D)}
    (real : RealSignature B b H σ) (sign : singleNegative σ a)
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical

local notation "d" => oneNegative a m
variable [IsTotallyReal F]

set_option maxHeartbeats 6000000 in
include real sign in
theorem odd_class_tables
    (r : RamifiedPrime B)
    (ambient : Affine.centrality d B.a B.b σ)
    (plane : Affine.centrality (d ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder d B.a B.b)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ a)
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ)
    (tower : ball.AlgebraicTower)
    (van : Picard.PELGeometricVanishing B.a σ a
      spectral.spectrum (tower.groups art))
    (tests : r.ClassTables (PositiveNorms.model norms hd σ)) :
    Principal.ActionOrderTwo (definingAction H) := by
  obtain ⟨c,nc,rfl⟩ : ∃ (c : F) (nc : c ≠ 0), Units.mk0 c nc = a :=
    ⟨a.val,a.ne_zero,Units.ext rfl⟩
  let _ : FiniteDimensional D W := Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective
  have dim : 3 + m = finrank D W := by rw [b.finrank_eq,finrank_pi_fintype]; simp
  let law := PositiveNorms.model norms hd σ
  obtain ⟨e,sig⟩ := real.prescribed hd law sign
  let box := standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)
  have sep := (ball.surface (tower.compared art van)).infinite.analytic.separation sig.2.1 sig.other
  have orderTwo : Affine.metaplectic (sig.diagonal m) B.a B.b :=
    (Affine.metaplectic_iff_order (I := Fin 3 ⊕ Fin m) (sig.diagonal m) B.a B.b).mpr mp
  have inv := odd_projective_invariance sig dim hd r (from_affine B _ ambient |>.rank hd)
    (from_affine B _ plane |>.rank hd) sep tests.projective box.level box.level_compact
  apply (signature_model sig law dim).order_two
  apply (Principal.model_order_two_iff _).mpr
  exact ((integral_of_rank_invariance sig hd inv).2
    (type_c_metaplectic _ σ hd (from_affine_meta B _ orderTwo))).1

set_option maxHeartbeats 6000000 in
include real sign in
theorem quaternionic_class_tables
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality d B.a B.b σ)
    (plane : Affine.centrality (d ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (d ∘ Sum.inl)) B.a B.b σ)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ a)
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ)
    (tower : ball.AlgebraicTower)
    (van : Picard.PELGeometricVanishing B.a σ a
      spectral.spectrum (tower.groups art))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B, r.ClassTables (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParitySchemeTraces (d ∘ Sum.inl) Z₁ v two)
    (mp : Affine.restrictionOrder d B.a B.b) :
    Principal.ActionOrderTwo (definingAction H) := by
  obtain ⟨c,nc,rfl⟩ : ∃ (c : F) (nc : c ≠ 0), Units.mk0 c nc = a :=
    ⟨a.val,a.ne_zero,Units.ext rfl⟩
  let _ : FiniteDimensional D W := Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective
  have dim : 3 + m = finrank D W := by rw [b.finrank_eq,finrank_pi_fintype]; simp
  let law := PositiveNorms.model norms hd σ
  obtain ⟨e,sig⟩ := real.prescribed hd law sign
  rcases Classical.em B.splitAway with away | away
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    apply (signature_model sig law dim).order_two
    exact quaternionic_residual_at_two sig dim hd wrong ambient plane (binary away)
      spectral ball (tower.compared art van) (other away v two wrong) mp
  obtain ⟨p,tests⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  intro Δ T _ _ _ j A Y h
  exact odd_class_tables (m := m) (b := b) (B := B) (H := H) (σ := σ)
    (a := Units.mk0 c nc) (real := real) (sign := sign) (hd := hd) p ambient plane mp spectral ball art tower van tests Y h

end
end ACSP.Arithmetic
