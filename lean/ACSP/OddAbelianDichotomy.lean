import ACSP.OddFiniteAbInvariance
import ACSP.AbelianDegreeOne

/-! # The odd ramified case without the global metaplectic calculation -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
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


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

set_option maxHeartbeats 4700000 in
theorem odd_cuspidal_ab_dichotomy
    (r : RamifiedPrime B)
    (higher : ∀ᶠ v in cofinite, (∃ t : ℕ, Balls.DegreeOneAt v t) →
      TrivialAbAway ((T).diagonal u) v)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero))
    (forms : PlaneCoordinates.OddMoving r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  obtain ⟨b,hb⟩ := ((mem_cofinite.mp higher).image below).bddAbove
  obtain ⟨t,ht,gt,_,⟨x⟩⟩ := further_place B 2 b
  have eq : t = below x.prime := (Nat.prime_dvd_prime_iff_eq ht.out (below_prime x.prime)).mp
    ((EmbeddingPrime.nat_mem x.σ _).mp (below_mem x.prime))
  have away : TrivialAbAway ((T).diagonal u) x.prime := by
    by_contra bad
    apply gt.not_ge
    rw [eq]
    exact hb ⟨x.prime,fun ok => bad (ok ⟨t,ht,x.field,x.field_ct,x.field_symm_ct⟩),rfl⟩
  have ambientAb : FiniteAbAway ((T).diagonal u) x.prime := by
    obtain ⟨V,cv,sub⟩ := away
    exact ⟨V,cv,inferInstance⟩
  have h := odd_cuspidal_ab_invariance sig dim hd r x ambientAb division split
    surface forms U cp
  exact degree_one_dichotomy B (sig.diagonal m) U cp h
    (higher.mono fun v ok hv => ok ⟨below v,hv.2.2.1⟩)
    (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm

set_option maxHeartbeats 4700000 in
theorem odd_average_dichotomy
    (r : RamifiedPrime B)
    (higher : ∀ᶠ v in cofinite, (∃ t : ℕ, Balls.DegreeOneAt v t) →
      TrivialAbAway ((T).diagonal u) v)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.AverageGalois (alg := r.completion.algebra) (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units r.completion.model)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  let norm := PositiveNorms.model norms hd σ
  have good : PlaneCoordinates.OddGoodGalois r.model Z₁ ((S).actions s) ((S).plane_standard s) := by
    exact LocalGroups.AverageGalois.good
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq forms
  exact odd_cuspidal_ab_dichotomy sig dim hd r higher division split surface
    (good.cuspidal hd norm).moving U cp

set_option maxHeartbeats 4700000 in
theorem odd_abelian_dichotomy
    (r : RamifiedPrime B)
    (higher : ∀ᶠ v in cofinite, (∃ t : ℕ, Balls.DegreeOneAt v t) →
      TrivialAbAway ((T).diagonal u) v)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.ZetaGalois (alg := r.completion.algebra) (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units r.completion.model)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  exact odd_average_dichotomy sig dim hd r higher division split surface
    (LocalGroups.ZetaGalois.average
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq forms) U cp

end
end ACSP.Arithmetic
