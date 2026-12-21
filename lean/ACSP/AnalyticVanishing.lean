import ACSP.AnalyticTowerComparison
import ACSP.GenericTowerVanishing

/-! # Localized vanishing of the direct limit on the analytic double quotients -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top

variable [IsTopologicalGroup H] [IsTopologicalGroup R] [ContinuousConstSMul Γ D]
    {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    {ι : Γ →* H} {ε : Γ →* S} {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I}
    (e : H ≃ₜ* S × GroupAt ℚ_[t] I) (diag : ∀ γ, e (ι γ) = (ε.prod τ) γ)
    (b : S ≃ₜ* R) (hb : ∀ γ, b (ε γ) = δ γ)
    [Fintype I] {k : Type} [Field k] (C : ParabolicCenter t I k)

def analyticVanishing (ι : Γ →* H) (D : Type) [TopologicalSpace D] [MulAction Γ D]
    (e : H ≃ₜ* S × GroupAt ℚ_[t] I) (C : ParabolicCenter t I k) : Prop :=
  ∃ N : OpenSubgroup S, ∀ U : OpenSubgroup S, U ≤ N → ∀ cp : IsCompact (U : Set S),
    (analyticCohomology ι D e U cp k).genericZero C

variable [T2Space D] [LocallyCompactSpace D] [ContractibleSpace D]
set_option maxHeartbeats 2200000 in
include diag hb in
theorem analyticVanishing.levels (tk : (t:k) ≠ 0) (v : analyticVanishing ι D e C) :
    ∃ W : OpenSubgroup R, ∀ U : OpenSubgroup R, U ≤ W → IsCompact (U : Set R) →
    let _ : MulAction Γ (R ⧸ U.toSubgroup) := MulAction.compHom _ δ
    ∀ [_hp : ∀ j, ProperlyDiscontinuousSMul Γ (Copies τ (R ⧸ U.toSubgroup) D j)]
      [_hf : ∀ j, IsCancelSMul Γ (Copies τ (R ⧸ U.toSubgroup) D j)],
      Correspondence.vanishing (fun q => PrincipalLevelSpectrum.of_parabolic q C)
        tk τ (R ⧸ U.toSubgroup) D := by
  obtain ⟨N,HN⟩ := v
  refine ⟨OpenSubgroup.comap b.symm.toMulEquiv.toMonoidHom b.symm.continuous N,?_⟩
  intro U le cp
  let B := OpenSubgroup.comap b.toMulEquiv.toMonoidHom b.continuous U
  have small : B ≤ N := by
    intro s hs
    have h : b.symm (b s) ∈ N := le (show b s ∈ U from hs)
    rwa [b.symm_apply_apply] at h
  let _ : MulAction Γ (R ⧸ U.toSubgroup) := MulAction.compHom _ δ
  intro inst hp hf
  exact LocalTower.genericZero.correspondence C tk
    (analyticComparison e b U cp D k diag hb (fun _ _ => rfl))
    (HN B small (b.toHomeomorph.isCompact_preimage.mpr cp))

end
end ACSP.Picard.Sim.Ball.DoubleCosets
