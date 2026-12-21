import ACSP.AdelicHeckeComparison

/-! # Uniformization and localized vanishing as independent hypotheses -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

attribute [local instance] AdelicOrbit.top OrbitSpace.top

variable (e : H ≃ₜ* R × GroupAt ℚ_[t] I) {ι : Γ →* H} {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I}
    (diag : ∀ γ, e (ι γ) = (δ.prod τ) γ) {U : Subgroup R} {V : LocalLevel t I}

local notation "P" q => LocalLevel.principal t I q
local notation "J" q:max a:max => LocalLevel.intersection q a
variable [IsTopologicalGroup R] [ContinuousConstSMul Γ D] [Fintype I] {k : Type} [Field k]
open PullSystem.Descent
attribute [local instance] ParabolicCenter.ringZ ComplexLevel.topBase ComplexLevel.topMiddle
variable (C : ParabolicCenter t I k)


variable [IsTopologicalGroup H]

def BettiTower.vanishing (T : BettiTower H) (e : H ≃ₜ* R × GroupAt ℚ_[t] I)
    (C : ParabolicCenter t I k) : Prop :=
  ∃ N : OpenSubgroup H, ∀ U : OpenSubgroup R, ∀ cp : IsCompact (U : Set R),
    ∀ j : ℕ, adelicLevel e U.toSubgroup (P j) ≤ N.toSubgroup →
    ∀ η : Torus ℚ_[t] I →* kˣ, IsLocallyConstant η → RegularCharacter η →
    let r := torusParameter η⁻¹
    IsLocallyConstant r → semisimpleParameter (Sim.diag.comp r) →
    (Set.range (Sim.diag.comp r)).Finite →
    (∃ w : weil t, w.val.2 = 1 ∧ Sim.diag (r w) ≠ 1) →
    (∀ α, DualRoot α → Wild.Acyclic (α.comp r)) →
      T.localizedAt C (localElement e) (levelAt e U cp (P j)) j r

include diag in
theorem Uniformizes.to_spectral {T : BettiTower H} (u : Uniformizes T ι D)
    (van : T.vanishing e C) : spectralAdelic e C diag D := by
  obtain ⟨N,h⟩ := van
  refine ⟨N ⊓ u.bound,?_⟩
  intro U cp q small
  have l₁ : adelicLevel e U.toSubgroup (P q) ≤ N.toSubgroup := fun _ hx => (small hx).1
  have l₂ : (levelAt e U cp (P q)).group ≤ u.bound.toSubgroup := fun _ hx => (small hx).2
  refine ⟨u.baseOrbit e U cp q l₂, fun a => u.middleOrbit e U cp q l₂ a,?_⟩
  intro η lc reg r ls semi fin ram ac
  exact u.spectral e diag C U cp q l₂ (h U cp q l₁ η lc reg ls semi fin ram ac)

end
end ACSP.Picard.Sim.Ball.DoubleCosets
