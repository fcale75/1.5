import ACSP.LargeGalois
import ACSP.OddDimensionTest
import ACSP.OddToralOrder
import ACSP.OddTraceCuspidal

/-! # Theorem B at odd ramification using good-prime traces and the norm-one test -/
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

set_option maxHeartbeats 4700000 in
private theorem odd_trace_order
    (r : RamifiedPrime B)
    (higher : ∀ᶠ v in cofinite, (∃ t : ℕ, Balls.DegreeOneAt v t) →
      TrivialAbAway ((T).diagonal u) v)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.TraceProjectiveGalois (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (double : HasDoubleClass ((T).diagonal u))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have f : PlaneCoordinates.OddMoving r.model Z₁ ((S).actions s) ((S).plane_standard s) :=
    PlaneCoordinates.trace_cuspidal hd (PositiveNorms.model norms hd σ) forms
  have h := odd_cuspidal_ab_dichotomy sig dim hd r higher division split
    (surface.separation sig.2.1 sig.other) f U cp
  exact ⟨h.iso.mpr double,h.finite⟩

set_option maxHeartbeats 4700000 in
theorem odd_large_order
    (r : RamifiedPrime B)
    (higher : ∀ᶠ v in cofinite, (∃ t : ℕ, Balls.DegreeOneAt v t) →
      TrivialAbAway ((T).diagonal u) v)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.LargeGalois (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (double : HasDoubleClass ((T).diagonal u))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have iff := LocalGroups.trace_iff_large
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
    (PlaneCoordinates.norm_of_line r.model Z₁) r.prime_odd r.ramified.decay
  exact odd_trace_order sig dim hd r higher division split surface (iff.mpr forms) double U cp

set_option maxHeartbeats 4700000 in
theorem odd_norm_one_order
    (r : RamifiedPrime B)
    (higher : ∀ᶠ v in cofinite, (∃ t : ℕ, Balls.DegreeOneAt v t) →
      TrivialAbAway ((T).diagonal u) v)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.NormOneGalois (alg := r.completion.algebra) (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units r.completion.model)
    (double : HasDoubleClass ((T).diagonal u))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have tr := LocalGroups.NormOneGalois.trace
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq forms
    r.prime r.prime_odd r.model.over
  exact odd_trace_order sig dim hd r higher division split surface tr double U cp

end
end ACSP.Arithmetic
