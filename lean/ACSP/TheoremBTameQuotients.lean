import ACSP.MovingPrimeTests
import ACSP.TheoremBRealSignature

/-! # The odd case of Theorem B using Hecke primes in tame quotients

Only constituents on which the norm-one principal units act nontrivially
are tested. The same prime test suffices for the odd branch of the
general quaternionic theorem. -/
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


def PrimeComparison (r : RamifiedPrime B) (law : B.NormTheorem) : Prop :=
  ∃ e : PadicAlgCl 2 ≃+* ℂ, MovingPrimeTests
    (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) r.divisionPlace e

variable {r : RamifiedPrime B} {law : B.NormTheorem}

theorem PrimeComparison.complex (hd : B.definite) (h : PrimeComparison r law) :
    r.ComplexForms law := by
  obtain ⟨e,t⟩ := h
  exact ⟨e,MovingPrimeTests.complex _ hd law t⟩

theorem WildTransfer.primes (h : WildTransfer r law) : PrimeComparison r law := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  obtain ⟨φ,e,h,depth⟩ := h
  exact ⟨e,WildConstituent.prime_tests (r := r.divisionPlace) (alg := r.completion.algebra)
    _ r.completion.model r.completion.norm_eq r.odd h depth⟩

theorem FiniteWildTests.primes (hd : B.definite) (h : FiniteWildTests r law) :
    PrimeComparison r law := ((WildTransfer.iff_finite_tests r hd law).mpr h).primes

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
theorem odd_tame_quotients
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
    (tests : PrimeComparison r (PositiveNorms.model norms hd σ)) :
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
  obtain ⟨ι,attachment⟩ := RamifiedPrime.ComplexForms.tame r _ (tests.complex hd)
  have inv := odd_separated_invariance sig dim hd r (from_affine B _ ambient |>.rank hd)
    (from_affine B _ plane |>.rank hd) sep ι attachment box.level box.level_compact
  apply (signature_model sig law dim).order_two
  apply (Principal.model_order_two_iff _).mpr
  exact ((integral_of_rank_invariance sig hd inv).2
    (type_c_metaplectic _ σ hd (from_affine_meta B _ orderTwo))).1

set_option maxHeartbeats 6000000 in
include real sign in
theorem quaternionic_tame_quotients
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
      ∃ r : RamifiedPrime B, PrimeComparison r (PositiveNorms.model norms hd σ))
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
  exact odd_tame_quotients (m := m) (b := b) (B := B) (H := H) (σ := σ)
    (a := Units.mk0 c nc) (real := real) (sign := sign) (hd := hd) p ambient plane mp spectral ball art tower van tests Y h

end
end ACSP.Arithmetic
