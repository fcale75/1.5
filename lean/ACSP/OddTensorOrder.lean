import ACSP.OddPolynomial
import ACSP.TensorCompatibility
import ACSP.FixedShimura

/-! # Theorem B at an odd ramified place using only tame compatibility at that place -/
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


set_option maxHeartbeats 2800000 in
omit [IsTotallyReal F] [FiniteDimensional D W] [CharZero D] in
private theorem tensor_polynomial
    (r : RamifiedPrime B)
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units) :
    LocalGroups.CuspidalPolynomial (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have h : LocalGroups.CuspidalPolynomial (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.TensorCompatibility.polynomial
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq hd (PositiveNorms.model norms hd σ)
      (Z₁).compact_normOne forms
  exact @h

set_option maxHeartbeats 2800000 in
theorem odd_tensor_finite
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t]) (odd : t ≠ 2)
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  have h : LocalGroups.CuspidalPolynomial (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units := by
    apply tensor_polynomial (m := m) sig hd r ι
    exact @forms
  exact odd_polynomial_finite sig dim hd r x odd ambientAb division split
    surface.betti.localization.toral h U cp

set_option maxHeartbeats 2800000 in
theorem odd_tensor_order
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have h : LocalGroups.CuspidalPolynomial (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units := by
    apply tensor_polynomial (m := m) sig hd r ι
    exact @forms
  exact odd_polynomial_order sig dim hd r x ambientAb division split
    surface.betti.localization.toral h pr U cp

end
end ACSP.Arithmetic

