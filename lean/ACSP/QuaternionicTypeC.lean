import ACSP.AdelicTypeC
import ACSP.OddBettiIntegral
import ACSP.QuaternionicTameIntegral

/-! # Theorem B with the type C hypotheses of centrality and the metaplectic calculation -/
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


def TypeCMetaplectic (B : QuaternionModel F D) {I : Type} [Fintype I] [DecidableEq I]
    (d : I → Fˣ) : Prop :=
  2 ≤ Fintype.card I → AdelicTypeC B d →
    Nonempty (MeasurableMeta ((FiniteIsometries.diagonal B d).prod
      (RealIsometries.diagonal B d)) ≃+ RootDual F)

omit [CharZero D] [IsTotallyReal F] in
theorem type_c_metaplectic {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
    (d : I → Fˣ) (σ : F →+* ℝ) (hd : B.definite) (mp : TypeCMetaplectic B d) :
    Nonempty (MeasurableMeta ((FiniteIsometries.diagonal B d).prod
      (RealIsometries.diagonal B d)) ≃+ RootDual F) :=
  mp (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) (adelic_type_c B d σ hd)

set_option maxHeartbeats 4200000 in
include dim in
theorem odd_type_c
    (r : RamifiedPrime B)
    (ambient : TypeCCentrality B (sig.diagonal m) σ)
    (plane : TypeCCentrality B (sig.diagonal m ∘ Sum.inl) σ)
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (forms : r.ComplexForms (PositiveNorms.model norms hd σ))
    (mp : TypeCMetaplectic B (sig.diagonal m)) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  exact (odd_tame_integral sig dim hd r (ambient.rank hd) (plane.rank hd) surface forms).2
    (type_c_metaplectic _ σ hd mp)

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_type_c
    (nonHamilton : ¬ Hamilton F D)
    (ambient : TypeCCentrality B (sig.diagonal m) σ)
    (plane : TypeCCentrality B (sig.diagonal m ∘ Sum.inl) σ)
    (binary : B.splitAway → TypeCCentrality B (firstTwo (sig.diagonal m ∘ Sum.inl)) σ)
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B, r.ComplexForms (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityGenericComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : TypeCMetaplectic B (sig.diagonal m)) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  exact (quaternionic_tame_integral sig dim hd nonHamilton (ambient.rank hd) (plane.rank hd)
    (fun away => (binary away).rank hd) surface ramified other).2
    (type_c_metaplectic _ σ hd mp)

end
end ACSP.Arithmetic
