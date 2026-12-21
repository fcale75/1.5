import ACSP.HeckeCoveringMaps
import Mathlib.Topology.Homeomorph.Quotient

/-! # Swapping the projections replaces a by its inverse

At the intermediate level this is right translation by a. It
identifies the second fiber with the first fiber for a⁻¹. -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter LocalLevel PullSystem.Descent
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q : ℕ} [Fintype I]
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
variable {a : GroupAt ℚ_[t] I}
open Copies
set_option maxHeartbeats 1100000

namespace Correspondence
variable {Z : Type} [TopologicalSpace Z]
local notation "E" => Mark τ X q a × D
local notation "Y" => Base τ X D q
local notation "W" => Middle τ X D q a

def swapLocal (q : ℕ) (a : G) :
    ((G) ⧸ (intersection q a).group) ≃ ((G) ⧸ (intersection q a⁻¹).group) :=
  Quotient.congr (Equiv.mulRight a) (by
    intro x y
    rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply,
      mem_intersection,mem_intersection]
    change _ ↔ (x*a)⁻¹*(y*a) ∈ fullLevel t I q ∧
      (a⁻¹)⁻¹*((x*a)⁻¹*(y*a))*a⁻¹ ∈ fullLevel t I q
    have e : (x*a)⁻¹*(y*a) = a⁻¹*(x⁻¹*y)*a := by rw [mul_inv_rev]; simp only [mul_assoc]
    rw [e,inv_inv,← mul_assoc a, mul_inv_cancel_left,mul_inv_cancel_right,and_comm])

def swapMark : Mark τ X q a ≃ₜ Mark τ X q a⁻¹ where
  toFun w := ⟨w.away,swapLocal q a w.localCoset⟩
  invFun w := ⟨w.away,(swapLocal q a).symm w.localCoset⟩
  left_inv w := by simp
  right_inv w := by simp

theorem swapMark_act (γ : Γ) (w : Mark τ X q a) : swapMark (γ • w) = γ • swapMark w := by
  obtain ⟨x,g,rfl⟩ := mark_rep w
  change mark τ q a⁻¹ (γ • x) (τ γ*g*a) = mark τ q a⁻¹ (γ • x) (τ γ*(g*a))
  rw [mul_assoc]

def swap : Middle τ X D q a ≃ₜ Middle τ X D q a⁻¹ :=
  let e := (swapMark (τ := τ) (X := X) (q := q) (a := a)).prodCongr (Homeomorph.refl D)
  Homeomorph.Quotient.congr e (by
    intro x y
    rw [MulAction.orbitRel_apply,MulAction.orbitRel_apply]
    apply exists_congr
    intro γ
    have eq : e (γ • y) = γ • e y := Prod.ext (swapMark_act γ y.1) rfl
    change γ • y = x ↔ γ • e y = e x
    rw [← eq,e.injective.eq_iff])

theorem first_swap (w : W) : first q a⁻¹ (swap w) = second q a w := by
  obtain ⟨⟨m,d⟩,rfl⟩ := Quotient.exists_rep w
  obtain ⟨x,g,rfl⟩ := mark_rep m
  change Quotient.mk (MulAction.orbitRel Γ _) (atPoint τ q x (g*a*1),d) =
    Quotient.mk _ (atPoint τ q x (g*a),d)
  rw [mul_one]

theorem second_swap (w : W) : second q a⁻¹ (swap w) = first q a w := by
  obtain ⟨⟨m,d⟩,rfl⟩ := Quotient.exists_rep w
  obtain ⟨x,g,rfl⟩ := mark_rep m
  change Quotient.mk (MulAction.orbitRel Γ _) (atPoint τ q x (g*a*a⁻¹),d) =
    Quotient.mk _ (atPoint τ q x (g*1),d)
  rw [mul_inv_cancel_right,mul_one]

variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [ProperlyDiscontinuousSMul Γ (Copies τ X D q)] [IsCancelSMul Γ (Copies τ X D q)]

theorem second_degree (a : G) (y : Y) :
    let B := (second (τ := τ) (X := X) (D := D) q a) ⁻¹' {y}
    Finite B ∧ Nat.card B = (intersection q a⁻¹).group.relIndex (K) := by
  intro B
  let B' := (first (τ := τ) (X := X) (D := D) q a⁻¹) ⁻¹' {y}
  let e : B ≃ B' := Equiv.subtypeEquiv swap.toEquiv (fun w => by
    change second q a w = y ↔ first q a⁻¹ (swap w) = y
    rw [first_swap])
  obtain ⟨fin,card⟩ := first_degree a⁻¹ y
  exact ⟨Finite.of_equiv _ e.symm,(Nat.card_congr e).trans card⟩

end Correspondence
end
end ACSP.Picard.Sim.Ball
