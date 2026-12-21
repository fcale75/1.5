import ACSP.TheoremBInfinite
import ACSP.WildConstituent

/-! # Theorem B from the local depth theorem and a Galois representation

There is no choice of a family of auxiliary Hecke systems. At a spherical
place a single local embedding suffices. At a division place the Galois
comparison concerns only traces on wild inertia. -/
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


open LocalGroups

def WildTransfer (r : RamifiedPrime B) (law : B.NormTheorem) : Prop :=
  ∃ (φ : WildParameter r.v r.completion.Carrier) (ι : PadicAlgCl 2 ≃+* ℂ),
    WildConstituent (r := r.divisionPlace)
      (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) φ ι ∧
    PositiveDepthComparison (r := r.divisionPlace) (alg := r.completion.algebra)
      φ r.completion.model

theorem WildTransfer.complex {r : RamifiedPrime B} {law : B.NormTheorem}
    (hd : B.definite) (h : WildTransfer r law) : r.ComplexForms law := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  obtain ⟨φ,ι,attach,depth⟩ := h
  exact ⟨ι,WildConstituent.complex (r := r.divisionPlace) (alg := r.completion.algebra)
    (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) φ ι
    r.completion.model hd law r.completion.norm_eq attach depth⟩

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical

local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)
variable [IsTotallyReal F]

set_option maxHeartbeats 4500000 in
include dim in
theorem odd_wild
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (centres : Picard.PELSpectrum F)
    (surface : Picard.PELInfiniteSurface B.a σ (Units.mk0 a sig.nonzero) centres)
    (forms : WildTransfer r (PositiveNorms.model norms hd σ)) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  have sep := surface.analytic.separation sig.2.1 sig.other
  have orderTwo : Affine.metaplectic (sig.diagonal m) B.a B.b :=
    (Affine.metaplectic_iff_order (I := Fin 3 ⊕ Fin m) (sig.diagonal m) B.a B.b).mpr mp
  apply (Principal.model_order_two_iff _).mpr
  obtain ⟨e,attachment⟩ := RamifiedPrime.ComplexForms.tame r _
    (forms.complex hd)
  have inv := odd_separated_invariance sig dim hd r (from_affine B _ ambient |>.rank hd)
    (from_affine B _ plane |>.rank hd) sep e attachment (box).level (box).level_compact
  exact ((integral_of_rank_invariance sig hd inv).2
    (type_c_metaplectic _ σ hd (from_affine_meta B _ orderTwo))).1

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_wild
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (centres : Picard.PELSpectrum F)
    (surface : Picard.PELInfiniteSurface B.a σ (Units.mk0 a sig.nonzero) centres)
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B, WildTransfer r (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityConstituentComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    apply (Principal.model_order_two_iff _).mpr
    have dual := (Affine.metaplectic_iff_order (I := Fin 3 ⊕ Fin m) (sig.diagonal m) B.a B.b).mpr mp
    have sep := surface.analytic.separation sig.2.1 sig.other
    exact (quaternionic_separated_at_two sig dim hd ambient plane (binary away) sep wrong
      ((other away v two wrong).semistable hd (PositiveNorms.model norms hd σ)) dual).1
  obtain ⟨r,forms⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  exact odd_wild sig dim hd r ambient plane mp centres surface forms

end
end ACSP.Arithmetic
