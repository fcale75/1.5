import ACSP.BallSurjection

/-! # Ordinary first cohomology at finite level equals principal invariants

Surjectivity of the comparison follows by lifting a singular class to
a cocycle on the labels. To descend a fixed class we average a smooth
representative. This works in every coefficient characteristic other
than the residue characteristic.
-/
namespace ACSP.Picard.Sim.Ball
open Singular Labels
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ} [Finite I]
local notation "G" => GroupAt ℚ_[t] I

namespace BettiLevels
variable {V : Type} [AddCommGroup V] [Module k V] {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}
    (B : BettiLevels τ X ρ) (tk : (t:k) ≠ 0)

set_option maxHeartbeats 700000 in
include tk in
theorem injective_level (h : Function.Surjective (singularClass (B.level q).cover k)) :
    Function.Injective (B.inc q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨c,rfl⟩ := h y
  let M := tower τ X k
  have zero := (B.value_zero M tk c).mp hy
  change (B.level q).cover.classOf k (fromLevel c) = 0
  rw [Components.class_zero,exact_iff M tk]
  exact Subtype.ext (Subtype.ext zero)

set_option maxHeartbeats 700000 in
omit [Finite I] in
include tk in
theorem descend_fixed (surj : Function.Surjective B.cycleMap)
    {v : V} (fix : ∀ a ∈ fullLevel t I q, ρ a v = v) :
    ∃ y, B.inc q y = v := by
  obtain ⟨x,rfl⟩ := surj v
  have h (a : G) (ha : a ∈ fullLevel t I q) :
      B.cycleMap (onCycles τ X k a x) = B.cycleMap x :=
    (B.equivariant a x).trans (fix a ha)
  obtain ⟨z,hz,stable⟩ := lift_full (V := ↥(cycles τ X k)) (W := V)
    (ρ := onCycles τ X k) tk q (cycles_smooth τ X k) B.cycleMap x h
  let c : atLevel τ X k q := ⟨z,stable⟩
  exact ⟨singularClass (B.level q).cover k c,(B.image_of_level c).symm.trans hz⟩

end BettiLevels

namespace Copies
variable {D : Type} [TopologicalSpace D] [ContractibleSpace D] [T2Space D]
    [LocallyCompactSpace D] [MulAction Γ D] [ContinuousConstSMul Γ D]
    [∀ n, ProperlyDiscontinuousSMul Γ (Copies τ X D n)]
    [∀ n, IsCancelSMul Γ (Copies τ X D n)]
local notation "S" => cohomology τ X D k
local notation "B" => levels (τ := τ) (X := X) (D := D) (k := k)

set_option maxHeartbeats 700000 in
theorem cycles_onto : Function.Surjective (B).cycleMap := by
  intro v
  obtain ⟨n,y,rfl⟩ := Module.DirectLimit.exists_of v
  obtain ⟨c,rfl⟩ := singular_surjective (τ := τ) (X := X) (k := k) (D := D) (q := n) y
  exact ⟨c.val,(B).image_of_level c⟩

theorem level_injective (tk : (t:k) ≠ 0) (n : ℕ) : Function.Injective ((S).inc n) :=
  (B).injective_level (q := n) tk (singular_surjective (τ := τ) (X := X) (k := k) (D := D) (q := n))

theorem lift_fixed (tk : (t:k) ≠ 0) {v : (S).Limit}
    (fix : ∀ a ∈ fullLevel t I q, (S).rep a v = v) : ∃ y, (S).inc q y = v :=
  (B).descend_fixed tk (cycles_onto (τ := τ) (X := X) (D := D) (k := k)) fix

end Copies
end
end ACSP.Picard.Sim.Ball
