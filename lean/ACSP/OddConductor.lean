import ACSP.OddPolynomial
import ACSP.CuspidalConductor

/-! # The odd ramified case of Theorem B with the Satake polynomial and conductor comparison -/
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

set_option maxHeartbeats 2400000 in
theorem odd_conductor_finite
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t]) (odd : t ≠ 2)
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.CuspidalConductor (alg := r.completion.algebra) (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units r.completion.model)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have h : LocalGroups.CuspidalPolynomial (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.CuspidalConductor.polynomial
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
    ((FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd) forms
  exact odd_polynomial_finite sig dim hd r x odd ambientAb division split surface h U cp

set_option maxHeartbeats 2400000 in
theorem odd_conductor_order
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.CuspidalConductor (alg := r.completion.algebra) (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units r.completion.model)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have h : LocalGroups.CuspidalPolynomial (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.CuspidalConductor.polynomial
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
    ((FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd) forms
  exact odd_polynomial_order sig dim hd r x ambientAb division split surface h pr U cp

end
end ACSP.Arithmetic
