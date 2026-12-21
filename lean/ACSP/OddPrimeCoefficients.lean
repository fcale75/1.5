import ACSP.PrimeShimura
import ACSP.QuaternionicIntegerKernel

/-! # The integral congruence kernel from comparison with prime coefficients -/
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
local notation "J" => (Fin 3 ⊕ Fin m)
local notation "A" => IntegralRows.representation B (Fin 3 ⊕ Fin m) (sig.diagonal m)
local notation "C₀" => MonoidHom.ker (Principal.projection
  (IntegralRows.representation B (Fin 3 ⊕ Fin m) (sig.diagonal m)))
local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)

variable [IsTotallyReal F]

set_option maxHeartbeats 4000000 in
include dim in
theorem odd_prime_coefficients (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.PrimeShimura B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.TraceOnFactors (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    :
    (t ≠ 2 → Finite (Ab C₀)) ∧
    (Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F) →
      Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀)) := by
  have sep := surface.fixed.betti.separation sig.2.1 sig.other
  let e := abEquiv (quaternionic_integer_kernel sig dim hd (box).level (box).level_compact).some
  constructor
  · intro odd
    have := odd_untwisted_finite sig dim hd r x odd ambientAb division split sep (wild_from_traces sig hd r ι forms)
      (box).level (box).level_compact
    exact Finite.of_injective e e.injective
  · intro pr
    obtain ⟨⟨z⟩,_⟩ := odd_untwisted_order sig dim hd r x ambientAb division split sep (wild_from_traces sig hd r ι forms)
      pr (box).level (box).level_compact
    exact ⟨⟨e.trans z⟩,Finite.of_injective _ (e.trans z).injective⟩

end
end ACSP.Arithmetic

