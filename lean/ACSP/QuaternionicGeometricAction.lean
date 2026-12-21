import ACSP.GeometricParity
import ACSP.TheoremBGeometricLattice

/-! # The two possible local comparisons for a non-Hamilton algebra -/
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

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_geometric_at_two
    {v : Balls.Place F} {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (wrong : ¬ (B.divisionAt v ↔ Odd (localDegree v)))
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ (Units.mk0 a sig.nonzero))
    (surface : ball.compared spectral.spectrum)
    (forms : GeometricParity (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  apply (Principal.model_order_two_iff _).mpr
  have dual := (Affine.metaplectic_iff_order (I := Fin 3 ⊕ Fin m) (sig.diagonal m) B.a B.b).mpr mp
  have sep := (ball.surface surface).infinite.analytic.separation sig.2.1 sig.other
  refine ((integral_of_rank_invariance sig hd ?_).2
    (type_c_metaplectic _ σ hd (from_affine_meta B _ dual))).1
  have ambientRank := (from_affine B _ ambient).rank hd
  have planeRank := (from_affine B _ plane).rank hd
  have binaryRank := (from_affine B _ binary).rank hd
  let norm := PositiveNorms.model norms hd σ
  let d := sig.diagonal m ∘ Sum.inl
  have neg : σ (d 0).val < 0 := sig.2.1
  have pos : 0 < σ (d 1).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have p := central_at_finite_place B d σ norm (i := 0) (j := 1) neg pos planeRank
  have smaller := binary_centrality (d := d) norm neg pos
    (CentralityAtRankTwo.pairs B _ σ binaryRank)
  have split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) :=
    unbounded_of_eventual B ⟨0,fun _ _ _ _ y => (p y.prime).orbits⟩
  obtain ⟨t,ht,_,_,x,_⟩ := split.one 3
  have big := central_at_finite_place B (sig.diagonal m) σ norm
    (i := Sum.inl 0) (j := Sum.inl 1) neg pos ambientRank x.prime
  have parameters := (forms.models hd norm).parameters σ hd norm wrong
  have van := (sep.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    (van.for_form hd sig norm dim)
  exact split_orbit_invariance sig norm dim hd two wrong x big.orbits p smaller
    (parameters.forms hd norm) surf (box).level (box).level_compact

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
theorem quaternionic_geometric_action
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
      ∃ r : RamifiedPrime B, GeometricTransfer r (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        GeometricParity (d ∘ Sum.inl) Z₁ v two)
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
    exact quaternionic_geometric_at_two sig dim hd wrong ambient plane (binary away)
      spectral ball (tower.compared art van) (other away v two wrong) mp
  obtain ⟨p,tests⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  intro Δ T _ _ _ j A Y h
  exact odd_translations (m := m) (b := b) (B := B) (H := H) (σ := σ)
    (a := Units.mk0 c nc) (real := real) (sign := sign) (hd := hd) p ambient plane mp spectral ball art tower van
    (tests.arithmetic.translations hd) Y h

end
end ACSP.Arithmetic

