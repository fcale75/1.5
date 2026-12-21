import ACSP.FixedBernsteinSurface
import ACSP.QuaternionicModTwoConductor

/-! # Theorem B at an odd division place with ordinary Bernstein localization -/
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


variable (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ)

set_option maxHeartbeats 1500000 in
omit [IsTotallyReal F] [FiniteDimensional D W] [CharZero D] in
theorem wild_from_mod_two
    (forms : LocalGroups.ModTwoOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units) (alg := r.completion.algebra)
      (Z₁).points r.completion.model ι) :
    LocalGroups.CuspidalWild (Z₁).points (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have residual : LocalGroups.ResidualOnFactors
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model ι := (LocalGroups.modTwoOnFactors_iff
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units) (alg := r.completion.algebra) (Z₁).points r.completion.model ι r.odd).mp forms
  have comp : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units := LocalGroups.ResidualOnFactors.compatibility
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units) (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
    ((FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd) residual
  have poly : LocalGroups.CuspidalPolynomial (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units := LocalGroups.TensorCompatibility.polynomial
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units) (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
    hd (PositiveNorms.model norms hd σ) (Z₁).compact_normOne comp
  intro X add mod ρ inf occ sm ad irr cc E ae me fe τ sn simple large span
  exact LocalGroups.CuspidalSatake.wild
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    Z₁ (LocalGroups.CuspidalPolynomial.satake (Z₁).points poly) ρ inf occ sm ad irr cc
    τ sn simple large span

set_option maxHeartbeats 1800000 in
theorem odd_bernstein_finite
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t]) (odd : t ≠ 2)
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedBernsteinSurface B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.ModTwoOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units) (alg := r.completion.algebra)
      (Z₁).points r.completion.model ι)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  exact odd_untwisted_finite sig dim hd r x odd ambientAb division split
    (surface.separation sig.2.1 sig.other) (wild_from_mod_two sig hd r ι forms) U cp

set_option maxHeartbeats 1800000 in
theorem odd_bernstein_order
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedBernsteinSurface B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.ModTwoOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units) (alg := r.completion.algebra)
      (Z₁).points r.completion.model ι)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact odd_untwisted_order sig dim hd r x ambientAb division split
    (surface.separation sig.2.1 sig.other) (wild_from_mod_two sig hd r ι forms) pr U cp

end
end ACSP.Arithmetic
