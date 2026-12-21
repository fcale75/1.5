import ACSP.FixedSeparation
import ACSP.CentralOddSurface
import ACSP.CentralQuaternionic

/-! # Theorem B at an odd ramified place from finite-level vanishing

Choose one split place for the ambient group. Centrality after
inversion is used on the plane. The surface input is at finite level
on ordinary singular cohomology of the polarized quotient.
-/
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

set_option maxHeartbeats 3300000 in
theorem odd_separated
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (higher : InvertedAt ((T).diagonal u) x.prime)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.ZetaGalois (alg := r.completion.algebra) (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units r.completion.model)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have good : PlaneCoordinates.OddGoodGalois r.model Z₁ ((S).actions s) ((S).plane_standard s) := by
    suffices conductor : LocalGroups.ConductorGalois (alg := r.completion.algebra) (Z₁).points
        (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units r.completion.model from
      conductor.good (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
    have : ProperSpace (r.v.adicCompletion F) := FiniteIdeles.proper r.v
    have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
    exact LocalGroups.ZetaGalois.conductor
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq forms
  have ram : ¬ B.splitAway := RamifiedPrime.exists_iff.mp ⟨r⟩
  exact quaternionic_from_unitary sig dim hd (fun h => (ram h).elim) x higher higherPlane
    (surface.fixed sig.2.1 sig.other) (fun _ => ⟨r,good.cuspidal hd norm⟩)
    (fun h => (ram h).elim) pr U cp

set_option maxHeartbeats 3300000 in
theorem odd_finite_betti
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (higher : InvertedAt ((T).diagonal u) x.prime)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedBetti B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.ZetaGalois (alg := r.completion.algebra) (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units r.completion.model)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact odd_separated sig dim hd r x higher higherPlane
    (surface.separation sig.2.1 sig.other) forms pr U cp

set_option maxHeartbeats 3800000 in
theorem quaternionic_separated
    (nonHamilton : ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (higher : InvertedAt ((T).diagonal u) x.prime)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero))
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact quaternionic_from_unitary sig dim hd (fun _ => nonHamilton) x higher higherPlane
    (surface.fixed sig.2.1 sig.other) odd split pr U cp

end
end ACSP.Arithmetic
