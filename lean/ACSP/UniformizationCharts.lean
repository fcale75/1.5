import ACSP.BettiTowerCohomology
import ACSP.CofinalTowerVanishing

/-! # Equivariant comparison between the complex points and analytic quotients -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top
variable [IsTopologicalGroup H] {T : BettiTower H} {ι : Γ →* H} (u : Uniformizes T ι D)
    {J K : CompactLevel H} (hJ : J.group ≤ u.bound.toSubgroup) (hK : K.group ≤ u.bound.toSubgroup)

def Uniformizes.identify (hK : K.group ≤ u.bound.toSubgroup) :
    (analyticTower ι D).points K ≃ₜ T.points K :=
  let e := Homeomorph.Quotient.congrRight (r := adelicRelation ι D K.group)
    (r' := Setoid.ker (u.chart K hK)) (fun z w => (u.fibers K hK z w).symm)
  e.trans (u.quotient K hK).homeomorph

theorem Uniformizes.identify_point (x : H) (d : D) :
    u.identify hK (Quotient.mk (adelicRelation ι D K.group) (x,d)) = u.chart K hK (x,d) := rfl

theorem Uniformizes.identify_shift {a : H} (h : J.permits K a)
    (z : (analyticTower ι D).points J) :
    u.identify hK ((analyticTower ι D).shift J K a h z) = T.shift J K a h (u.identify hJ z) := by
  obtain ⟨⟨x,d⟩,rfl⟩ := Quotient.exists_rep z
  exact (u.equivariant J K hJ hK a h x d).symm

theorem Uniformizes.identify_pull {a : H} (h : J.permits K a) {k : Type} [Field k]
    (x : H1 ((analyticTower ι D).points K) k) :
    (pullEquiv (u.identify hJ) k).symm (pullback ((analyticTower ι D).shift J K a h) k x) =
    pullback (T.shift J K a h) k ((pullEquiv (u.identify hK) k).symm x) := by
  change pullback (continuousOf (u.identify hJ).symm) k (pullback _ k x) =
    pullback _ k (pullback (continuousOf (u.identify hK).symm) k x)
  rw [pull_twice,pull_twice]
  congr 2
  apply ContinuousMap.ext
  intro y
  change (analyticTower ι D).shift J K a h ((u.identify hJ).symm y) =
    (u.identify hK).symm (T.shift J K a h y)
  apply (u.identify hK).injective
  rw [u.identify_shift hJ hK h,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

end
end ACSP.Picard.Sim.Ball.DoubleCosets
