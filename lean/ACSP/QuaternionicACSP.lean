import ACSP.OddAbelianOrder
import ACSP.DegreeOneBound
import ACSP.SurfaceBinary
import ACSP.AbelianDichotomy

/-! # ACSP in the non-Hamilton quaternionic case

The congruence theorem with one place inverted is used for the plane
and ambient groups. For finiteness no metaplectic input is needed.
The exact order is two precisely when the metaplectic kernel has a
class of order two.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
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


local notation "Q" => IsometryFactors.actions (FiniteIsometries.factors B
  (sig.diagonal m ∘ Sum.inl)) (FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl))

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.arithmeticPrimes F))
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 3200000 in
/-- A single odd division place suffices. This proof makes no assumption
about the stabilizer or the comparison of invariants above two. -/
theorem odd_ramified_dichotomy
    (r : RamifiedPrime B)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (forms : PlaneCoordinates.OddAttachments r.model Z₁ ((S).actions s) ((S).plane_standard s)
      (FiniteIdeles.arithmeticPrimes F) cft)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  let norm := PositiveNorms.model norms hd σ
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ar := FiniteIsometries.rational_perfect (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) hd norms (by simp; omega) neg pos higher
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    ((surfaces.unitary (fun ν => (hd ν).1)).for_form hd sig norm dim)
  have primes := FiniteIdeles.Progression.primes_arithmetic (F := F) FiniteIdeles.prime_progressions
  have fm := (forms.parameters primes hd norm).forms hd norm
  exact odd_dichotomy sig norm dim hd r ar higherPlane fm surf U cp

set_option maxHeartbeats 3200000 in
theorem quaternionic_of_unitary
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.UnitaryVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        ∃ Δ : (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).Definite,
          PlaneCoordinates.ClassicalForms Δ)
    (split : B.splitAway →
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.SplitParameters (sig.diagonal m ∘ Sum.inl) Z₁)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  let norm := PositiveNorms.model norms hd σ
  have : SecondCountableTopology (N).H := FiniteIsometries.second B (sig.diagonal m) U cp
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ambient := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have plane := FiniteIsometries.strong_indefinite (d := sig.diagonal m ∘ Sum.inl)
    (i := 0) (j := 1) norm neg pos
  have pair := FiniteIsometries.strong_indefinite (d := firstTwo (sig.diagonal m ∘ Sum.inl))
    (i := 0) (j := 1) norm neg pos
  have unitary := FiniteIsometries.frame_approximation hd (sig.plane norm dim)
  have strong : (Q).SplitStrong := ⟨(S).strong_stabilizer_of_dense s pair.dense,unitary⟩
  have ar := FiniteIsometries.rational_perfect (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) hd norms (by simp; omega) neg pos higher
  have : Group.IsPerfect (B.hermitian (sig.diagonal m)).group := ar.perfect
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    (surfaces.for_form hd sig norm dim)
  have tests : FiniteIsometries.Tests norm (((S).productPlane T s u).embedding.level U) := by
    refine ⟨?_,?_,LocalQuaternion.invariants_everywhere B⟩
    · intro ram
      obtain ⟨r,Δ,fm⟩ := odd ram
      exact ⟨r,_,PlaneCoordinates.odd_of_surfaces_at_split hd strong higherPlane surf fm _⟩
    intro sp
    obtain ⟨smaller,parameters⟩ := split sp
    exact (parameters.forms hd norm).hypotheses hd strong surf higherPlane smaller _
  have bound := FiniteIsometries.invariant_bound B (sig.diagonal m) U cp ambient.dense higher
  apply abelian_dichotomy ((T).diagonal u) U cp (sig.coordinates norm dim).symm ambient.dense bound
  intro ℓ hl
  have : Fact ℓ.Prime := ⟨hl⟩
  refine ⟨Coeff ℓ,inferInstance,inferInstance,fun x => ?_⟩
  by_contra nx
  exact nonHamilton (recognize_isometry_form sig norm dim cp hd ambient.dense plane.dense
    (fun v => (higher v).level U) tests nx).2

set_option maxHeartbeats 3200000 in
theorem quaternionic_of_forms
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        ∃ Δ : (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).Definite,
          PlaneCoordinates.ClassicalForms Δ)
    (split : B.splitAway →
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.SplitParameters (sig.diagonal m ∘ Sum.inl) Z₁)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  exact quaternionic_of_unitary sig dim hd nonHamilton higher higherPlane
    (surfaces.unitary (fun ν => (hd ν).1)) odd split U cp

set_option maxHeartbeats 3200000 in
theorem quaternionic_dichotomy
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddAttachments r.model Z₁ ((S).actions s) ((S).plane_standard s) (FiniteIdeles.arithmeticPrimes F) cft)
    (split : B.splitAway →
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.ParityParameters (sig.diagonal m ∘ Sum.inl) Z₁ (FiniteIdeles.arithmeticPrimes F) cft)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  let norm := PositiveNorms.model norms hd σ
  have primes := FiniteIdeles.Progression.primes_arithmetic (F := F) FiniteIdeles.prime_progressions
  refine quaternionic_of_forms sig dim hd nonHamilton higher higherPlane surfaces ?_ ?_ U cp
  · intro ram
    obtain ⟨r,h⟩ := odd ram
    exact ⟨r,_,(h.parameters primes hd norm).forms hd norm⟩
  intro sp
  obtain ⟨smaller,parameters⟩ := split sp
  obtain ⟨count,pos',ch⟩ := FiniteIdeles.sample_counting (FiniteIdeles.arithmeticPrimes F)
  exact ⟨smaller,parameters.forms σ primes pos' ch (FiniteIdeles.degree_one_dense F) hd norm⟩

set_option maxHeartbeats 3200000 in
theorem quaternionic_acsp
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddAttachments r.model Z₁ ((S).actions s) ((S).plane_standard s) (FiniteIdeles.arithmeticPrimes F) cft)
    (split : B.splitAway →
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.ParityParameters (sig.diagonal m ∘ Sum.inl) Z₁ (FiniteIdeles.arithmeticPrimes F) cft)
    (away : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      FiniteIsometries.AtOdd.degreeOne v → TrivialAway ((T).diagonal u) v)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nat.card (Ab (congruence ρ U cp).ker) = Nat.card (MeasurableMeta ρ) ∧
      Nat.card (Ab (congruence ρ U cp).ker) ∣ 2 ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have h := quaternionic_dichotomy sig dim hd cft nonHamilton higher higherPlane surfaces odd split U cp
  have size := FiniteIsometries.degree_one_bound B (sig.diagonal m) away
  exact ⟨(h.card_eq size).trans (order_in_coordinates ((T).diagonal u)
    (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm).symm,h.bound,h.finite⟩

end
end ACSP.Arithmetic
