import ACSP.CentralQuaternionic
import ACSP.BinaryPerfect

/-! # Theorem B from centrality and congruence of rational quadratic characters -/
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

set_option maxHeartbeats 3800000 in
theorem quaternionic_quadratic_surface
    (cong : QuadraticCongruence ((T).diagonal u))
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, CentralAway ((T).diagonal u) v)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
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
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have perf := FiniteIsometries.rational_perfect_quadratic (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) hd norms (by simp; omega) neg pos cong
  exact quaternionic_central_surface sig dim hd perf nonHamilton higher higherPlane
    surface odd split pr U cp

set_option maxHeartbeats 3800000 in
theorem quaternionic_binary_surface
    (cong : QuadraticCongruence (FiniteIsometries.diagonal B (firstTwo (sig.diagonal m ∘ Sum.inl))))
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, CentralAway ((T).diagonal u) v)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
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
  have positive : ∀ i, i ≠ Sum.inl 0 → sig.diagonal m i = 1 := positive_entries _ _
  have small := FiniteIsometries.perfect_by_binary B hd norms (sig.diagonal m ∘ Sum.inl)
    (σ := σ) sig.2.1 (fun k hk => positive _ (fun e => hk (Sum.inl.inj e))) cong
  have perf := B.perfect_of_block (sig.diagonal m) (i := 0) (j := 1) (by decide) positive
    hd (PositiveNorms.model norms hd σ) small
  exact quaternionic_central_surface sig dim hd perf nonHamilton higher higherPlane
    surface odd split pr U cp

end
end ACSP.Arithmetic
