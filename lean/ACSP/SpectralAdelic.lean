import ACSP.SingleGroupOrbit

/-! # Spectral vanishing for the original adelic orbits -/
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

def spectralAdelic (diag : ∀ γ, e (ι γ) = (δ.prod τ) γ)
    (D : Type) [TopologicalSpace D] [MulAction Γ D] [ContinuousConstSMul Γ D] : Prop :=
  ∃ N : OpenSubgroup H, ∀ U : OpenSubgroup R, IsCompact (U : Set R) →
    ∀ j : ℕ, adelicLevel e U.toSubgroup (P j) ≤ N.toSubgroup →
    ∃ (X : AdelicOrbit ι (adelicLevel e U.toSubgroup (P j)) D)
      (L : ∀ g, AdelicOrbit ι (adelicLevel e U.toSubgroup (J j g)) D),
    ∀ η : Torus ℚ_[t] I →* kˣ, IsLocallyConstant η → RegularCharacter η →
    let r := torusParameter η⁻¹
    IsLocallyConstant r → semisimpleParameter (Sim.diag.comp r) →
    (Set.range (Sim.diag.comp r)).Finite →
    (∃ w : weil t, w.val.2 = 1 ∧ Sim.diag (r w) ≠ 1) →
    (∀ α, DualRoot α → Wild.Acyclic (α.comp r)) →
      (OrbitSpace.diagram U.isOpen (X.split e diag) (fun g => (L g).split e diag)).spectralZero C r

theorem spectralAdelic.split (van : spectralAdelic e C diag D) :
    spectralAtComplex C δ τ D := by
  obtain ⟨N,h⟩ := van
  refine ⟨OpenSubgroup.comap e.symm.toMulEquiv.toMonoidHom e.symm.continuous N,?_⟩
  intro U cp j small
  have le : adelicLevel e U.toSubgroup (P j) ≤ N.toSubgroup := by
    intro x hx
    have he : e.symm (e x) ∈ N := small (show e x ∈ U.toSubgroup.prod (fullLevel t I j) from hx)
    rwa [e.symm_apply_apply] at he
  obtain ⟨X,L,hX⟩ := h U cp j le
  exact ⟨X.split e diag,fun g => (L g).split e diag,hX⟩

end
end ACSP.Picard.Sim.Ball.DoubleCosets

