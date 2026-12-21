import ACSP.BallHeckePull

/-! # Localizing ordinary singular cohomology using the explicit Hecke sums -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q n : ℕ}
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q

namespace Copies
variable {Z : Type} [TopologicalSpace Z]

set_option maxHeartbeats 1800000
open LocalInertia Weil Generation FiniteComparison PullSystem.Descent
attribute [local instance] ParabolicCenter.ringZ WildTraceCenter.ringZ
variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ X D j)]
    [∀ j, IsCancelSMul Γ (Copies τ X D j)]
    [Fintype I] (P : ParabolicCenter t I k)
local notation "V" q => H1 (Base τ X D q) k

def singularCenter (q : ℕ) (z : P.Z) : Module.End k (V q) :=
  singularHecke (τ := τ) (X := X) (D := D) (convolutionCenterMap q P.center z).val

variable (d : (cohomology τ X D k).Descent)

include d in
theorem singularCenter_eq (q : ℕ) (z : P.Z) :
    singularCenter (τ := τ) (X := X) (D := D) P q z =
      d.specializeLevel q (centralOp P.center q) z := by
  unfold singularCenter
  rw [singularHecke_eq _ d]
  let e := (HeckeFunction.centerEquiv :
      Subring.center (HeckeFunction (fullLevel t I q) k) ≃+*
      Subring.center (hecke (fullLevel t I q) k))
  have h : e (convolutionCenterMap q P.center z) = heckeCenterMap q P.center z :=
    e.apply_symm_apply _
  change d.heckeOp q (convolutionCenterMap q P.center z).val.operator = _
  rw [← HeckeFunction.center_operator,h]
  rfl

def singularLocalized (q : ℕ) (θ : P.Z →+* k) : Prop :=
  ∃ ρ : P.Z →+* Module.End k (V q),
    (∀ z, ρ z = singularCenter (τ := τ) (X := X) (D := D) P q z) ∧
      (letI : Module P.Z (V q) := Module.compHom _ ρ
       Subsingleton (LocalizationAt θ (V q)))

include d in
theorem singularLocalized_iff (q : ℕ) (θ : P.Z →+* k) :
    singularLocalized (τ := τ) (X := X) (D := D) P q θ ↔
      d.localizedZero q (centralOp P.center q) θ := by
  constructor
  · rintro ⟨ρ,act,h⟩
    have eq : ρ = d.specializeLevel q (centralOp P.center q) :=
      RingHom.ext fun z => (act z).trans (singularCenter_eq P d q z)
    subst ρ
    exact h
  intro h
  exact ⟨_,fun z => (singularCenter_eq P d q z).symm,h⟩

def singularVanishing (τ : Γ →* GroupAt ℚ_[t] I) (X D : Type)
    [MulAction Γ X] [TopologicalSpace D] [MulAction Γ D] [T2Space D]
    [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ X D j)]
    [∀ j, IsCancelSMul Γ (Copies τ X D j)] : Prop :=
  ∀ r : weil t →* Torus k I, WeilRegular r → (Set.range (diag.comp r)).Finite →
    (RingHom.ker (P.eval (diag.comp r))).IsMaximal →
    ∃ᶠ q in atTop, singularLocalized (τ := τ) (X := X) (D := D) P q (P.eval (diag.comp r))

include d in
theorem singularVanishing.above (h : singularVanishing P τ X D) :
    d.vanishesAbove P.wild := by
  apply (d.geometric_iff P).mp
  intro r reg fin max
  apply (h r reg fin max).mono
  intro q van n hn eq
  exact d.above_of_localized P.center _ q ((singularLocalized_iff P d q _).mp van) n eq

end Copies
end
end ACSP.Picard.Sim.Ball
