import ACSP.PicardWildTraces
import ACSP.OddInertialSurface
import ACSP.QuaternionicSemistable

/-! # Theorem B for non-Hamilton quaternion algebras

Both branches use the same degree-one vanishing on the complex
Picard surface with only traces on wild inertia at the split prime.
For odd ramification the division prime also uses only wild traces.
If every odd place splits, the extra local comparison is used
at a place above two where the invariant differs from Hamilton's. -/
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

set_option maxHeartbeats 4200000 in
include dim in
theorem odd_from_wild_traces
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (surface : Picard.WildTraceSurface B.a σ (Units.mk0 a sig.nonzero))
    {dataSet : Set (LocalGroups.HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (transfer : LocalGroups.transferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
        (FiniteQuaternions.ordinary B)).points dataSet)
    (good : LocalGroups.goodAttachment dataSet ι)
    (localMatch : LocalGroups.wildCompatibility dataSet ι)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  have sep := surface.separation sig.2.1 sig.other
  have level := r.level_of_transfer (PositiveNorms.model norms hd σ) transfer good localMatch
  obtain ⟨e,attachment⟩ := RamifiedPrime.ComplexForms.tame r _
    (RamifiedPrime.LevelForms.complex r _ hd level)
  have inv := odd_separated_invariance sig dim hd r (from_affine B _ ambient |>.rank hd)
    (from_affine B _ plane |>.rank hd) sep e attachment (box).level (box).level_compact
  exact (integral_of_rank_invariance sig hd inv).2
    (type_c_metaplectic _ σ hd (from_affine_meta B _ mp))

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_traces_at_two
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (surface : Picard.WildTraceSurface B.a σ (Units.mk0 a sig.nonzero))
    {v : Balls.Place F} {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (wrong : ¬ (B.divisionAt v ↔ Odd (localDegree v)))
    (forms : ParitySemistableComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  refine (integral_of_rank_invariance sig hd ?_).2
    (type_c_metaplectic _ σ hd (from_affine_meta B _ mp))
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
  have parameters := forms.periods.models.models.parameters σ hd norm wrong
  have sep := surface.separation sig.2.1 sig.other
  have van := (sep.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    (van.for_form hd sig norm dim)
  exact split_orbit_invariance sig norm dim hd two wrong x big.orbits p smaller
    (parameters.forms hd norm) surf (box).level (box).level_compact


set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_from_wild_traces
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (surface : Picard.WildTraceSurface B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (family : Set (LocalGroups.HeckeDataAt r.v)) (ι : PadicAlgCl 2 ≃+* ℂ),
        LocalGroups.transferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
          r.completion.model (Z₁).points family ∧
        LocalGroups.goodAttachment family ι ∧ LocalGroups.wildCompatibility family ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParitySemistableComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    exact quaternionic_traces_at_two sig dim hd ambient plane (binary away) surface wrong
      (other away v two wrong) mp
  obtain ⟨r,family,ι,transfer,good,localMatch⟩ := ramified (RamifiedPrime.exists_iff.mpr away)
  exact odd_from_wild_traces sig dim hd r ambient plane surface transfer good localMatch mp

end
end ACSP.Arithmetic



