import ACSP.OrbitTowerComparison

/-! # Comparison with the full adelic quotient, including the away isomorphism -/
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
    (U : OpenSubgroup R) (cp : IsCompact (U : Set R))
    [MulAction Γ (R ⧸ U.toSubgroup)] (act : ∀ γ r, γ • (QuotientGroup.mk r : R ⧸ U.toSubgroup) =
      QuotientGroup.mk (δ γ * r))
    [Fintype I]
set_option maxHeartbeats 1500000

def analyticComparison (D : Type) [TopologicalSpace D] [MulAction Γ D] [ContinuousConstSMul Γ D]
    (k : Type) [Field k] (diag : ∀ γ, e (ι γ) = (ε.prod τ) γ)
    (hb : ∀ γ, b (ε γ) = δ γ)
    (act : ∀ γ r, γ • (QuotientGroup.mk r : R ⧸ U.toSubgroup) = QuotientGroup.mk (δ γ * r)) :
    FiniteComparison (Copies.cohomology τ (R ⧸ U.toSubgroup) D k)
      (analyticCohomology ι D e (OpenSubgroup.comap b.toMulEquiv.toMonoidHom b.continuous U)
        (b.toHomeomorph.isCompact_preimage.mpr cp) k).restriction := by
  let u := analyticUniformization ι D
  let B := OpenSubgroup.comap b.toMulEquiv.toMonoidHom b.continuous U
  have bc : IsCompact (B : Set S) := b.toHomeomorph.isCompact_preimage.mpr cp
  let J := levelAt e B bc
  have small (V : LocalLevel t I) : (J V).group ≤ u.bound.toSubgroup := le_top
  let X := fun V => (u.atLevel (J V) (small V)
    (show (J V).group = adelicLevel e B.toSubgroup V from rfl)).split e diag
  let Y : ∀ V, OrbitSpace δ τ U.toSubgroup D V := fun V => (X V).changeAway b hb
  apply (comparison δ τ U.toSubgroup act D k).compose
  refine compareOrbitTower (U := U) Y (analyticCohomology ι D e B bc k) ?_
  intro V W a h
  have eq : (Y V).translate (Y W) U.isOpen h = analyticMap ι D e B bc h :=
    (change_translate b hb (X V) (X W) U.isOpen h).trans
      (u.translate e diag (J V) (J W) (small V) (small W) rfl rfl
        B.isOpen h (permits_local e B bc h) rfl)
  exact congrArg (fun m => pullback m k) eq.symm

end
end ACSP.Picard.Sim.Ball.DoubleCosets
