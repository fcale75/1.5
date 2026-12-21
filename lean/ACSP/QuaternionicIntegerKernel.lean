import ACSP.IntegralPairingGroup
import ACSP.OddTraceTest
import ACSP.QuaternionicStandardInputs

/-! # Theorem B for the map to the inverse limit of integral reductions -/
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

omit [FiniteDimensional D W] in
include hd in
theorem quaternionic_integer_dense : DenseRange ((T).diagonal u) := by
  have neg : σ (d₀ (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (d₀ (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have dense := strong_indefinite (d := d₀) (i := Sum.inl 0) (j := Sum.inl 1)
    (PositiveNorms.model norms hd σ) neg pos
  exact dense.dense

set_option maxHeartbeats 1600000 in
omit [FiniteDimensional D W] in
include hd in
theorem quaternionic_integer_completion :
    ∃ e : Principal.inverseLimit A ≃ₜ* (box).level.toSubgroup,
      ∀ x, e (Principal.projection A x) =
        congruence ((T).diagonal u) (box).level (box).level_compact x := by
  exact integer_completion B J d₀ (quaternionic_integer_dense sig hd)

set_option maxHeartbeats 1800000 in
theorem quaternionic_integer_kernel (V : OpenSubgroup (N).H) (cv : IsCompact (V : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (C₀ ≃ₜ* (congruence ρ V cv).ker) := by
  let norm := PositiveNorms.model norms hd σ
  let e := (change_kernel ((T).diagonal u) V cv (sig.coordinates norm dim).symm).some
  let a := (kernel_at_levels ((T).diagonal u) (box).level V (box).level_compact cv (quaternionic_integer_dense sig hd)).some
  rw [Principal.projection_kernel,kernel_eq]
  exact ⟨a.trans e.symm⟩

variable [IsTotallyReal F]

set_option maxHeartbeats 2400000 in
include dim in
theorem odd_integer_order (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedBernsteinSurface B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.TraceOnFactors (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    : Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  obtain ⟨⟨z⟩,_⟩ := odd_trace_order sig dim hd r ι x ambientAb division split surface forms
    pr (box).level (box).level_compact
  let e := (abEquiv (quaternionic_integer_kernel sig dim hd (box).level (box).level_compact).some).trans z
  exact ⟨⟨e⟩,Finite.of_injective e e.injective⟩

set_option maxHeartbeats 2400000 in
include dim in
theorem quaternionic_integer_order
    (nonHamilton : ¬ Hamilton F D)
    (central : QuaternionicCentrality B σ)
    (P : Picard.Correspondences F)
    (surface : Picard.SurfaceVanishingFor B.a σ P (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        LocalGroups.TensorCompatibility (Z₁).points ι
          (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityTraceForms (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F)) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  obtain ⟨⟨z⟩,_⟩ := quaternionic_standard_order sig dim hd nonHamilton central P surface
    ramified other (box).level (box).level_compact pr
  let e := (abEquiv (quaternionic_integer_kernel sig dim hd (box).level (box).level_compact).some).trans z
  exact ⟨⟨e⟩,Finite.of_injective e e.injective⟩

end
end ACSP.Arithmetic
