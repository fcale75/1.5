import ACSP.PrimeCohomologyComparison
import ACSP.CoverMonodromy

/-! # Comparison in degree one from monodromy of finite torsors

A choice of profinite groups detecting finite covers and classification
of torsors suffice. Pullback need only be tested on loops at one point
per component. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {H R I : Type} [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R]
    {ℓ t : ℕ} [Fact ℓ.Prime] [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top


open scoped TensorProduct


structure TorsorComparison (T : BettiTower H) (A : PrimeCohomology H ℓ) where
  bound : OpenSubgroup H
  groups : ∀ K : CompactLevel H, K.group ≤ bound.toSubgroup → CoverGroups (T.points K)
  finite : ∀ K : CompactLevel H, K.group ≤ bound.toSubgroup → finiteComponentsFG (T.points K)
  classify : ∀ K hK, A.space K ≃+ (groups K hK).characters (ZMod ℓ)
  base : ∀ K, Set (T.points K)
  meets : ∀ K x, ∃ y ∈ base K, Joined y x
  pull : ∀ {J K : CompactLevel H} {a : H} (h : J.permits K a) hJ hK
    (v : A.space K) (x : T.points J), x ∈ base J → ∀ p : FundamentalGroup (T.points J) x,
      (classify J hJ (A.pull h v)).val x ((groups J hJ).includeLoop x p) =
      (classify K hK v).val (T.shift J K a h x)
        ((groups K hK).includeLoop _ (FundamentalGroup.map (T.shift J K a h) x p))

namespace TorsorComparison
variable {T : BettiTower H} {A : PrimeCohomology H ℓ} (M : TorsorComparison T A)

def linear (K : CompactLevel H) (hK : K.group ≤ M.bound.toSubgroup) :
    A.space K ≃ₗ[ZMod ℓ] (M.groups K hK).characters (ZMod ℓ) :=
  { M.classify K hK with map_smul' := ZMod.map_smul (M.classify K hK) }

def artin (M : TorsorComparison T A) : ArtinComparison T A where
  bound := M.bound
  finite K hK := by
    have := (M.groups K hK).finite_characters (ZMod ℓ) (M.finite K hK)
    exact Finite.of_injective _ (M.classify K hK).injective
  compare K hK := (M.linear K hK).trans ((M.groups K hK).comparison (ZMod ℓ)).symm
  natural := by
    intro J K a h hJ hK v
    apply ((M.groups J hJ).comparison (ZMod ℓ)).injective
    rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    apply (M.groups J hJ).ext_on_components (M.meets J)
    intro x hx p
    rw [CoverGroups.on_loop,loops_natural,← CoverGroups.on_loop (M.groups K hK)]
    rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact M.pull h hJ hK v x hx p

end TorsorComparison
end
end ACSP.Picard.Sim.Ball.DoubleCosets
