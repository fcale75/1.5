import ACSP.PrimeCohomologyComparison
import ACSP.AdelicDomainChange

/-! # Artin comparison on the explicit analytic tower

Pass to the intersection of the bounds for comparison and uniformization.
The identification then commutes with every permitted translation. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular Topology
noncomputable section
variable {Γ H D : Type} [Group Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace D] [MulAction Γ D] {ι : Γ →* H} {T : BettiTower H}
    {ℓ : ℕ} [Fact ℓ.Prime] {A : PrimeCohomology H ℓ}
attribute [local instance] BettiTower.top

def ArtinComparison.onQuotient (c : ArtinComparison T A) (u : Uniformizes T ι D) :
    ArtinComparison (analyticTower ι D) A where
  bound := c.bound ⊓ u.bound
  finite K h := c.finite K (fun _ hx => (h hx).1)
  compare K h :=
    (c.compare K (fun _ hx => (h hx).1)).trans
      (pullEquiv (u.identify (K := K) (fun _ hx => (h hx).2)) (ZMod ℓ))
  natural := by
    intro J K a h hJ hK x
    have hj : J.group ≤ u.bound.toSubgroup := fun _ hx => (hJ hx).2
    have hk : K.group ≤ u.bound.toSubgroup := fun _ hx => (hK hx).2
    apply (pullEquiv (u.identify hj) (ZMod ℓ)).symm.injective
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply,u.identify_pull hj hk h,
      LinearEquiv.symm_apply_apply,c.natural h]

end
end ACSP.Picard.Sim.Ball.DoubleCosets
