import ACSP.AnalyticAdelicTower
import ACSP.TowerScalarComparison

/-! # Chart pullbacks commute with every right translation -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top

variable {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : OpenSubgroup R}
    {V W : LocalLevel t I} {a : GroupAt ℚ_[t] I}
    [IsTopologicalGroup R] [ContinuousConstSMul Γ D]
    {k : Type} [Field k]

theorem OrbitSpace.pull_translate (X : OrbitSpace δ τ U.toSubgroup D V)
    (Y : OrbitSpace δ τ U.toSubgroup D W) (h : V.allows W a)
    (x : H1 (Space δ τ U.toSubgroup D W) k) :
    (pullEquiv (X.chart U.isOpen) k).symm (pullback (project h) k x) =
      pullback (X.translate Y U.isOpen h) k ((pullEquiv (Y.chart U.isOpen) k).symm x) := by
  change pullback (continuousOf (X.chart U.isOpen).symm) k (pullback (project h) k x) =
    pullback (X.translate Y U.isOpen h) k (pullback (continuousOf (Y.chart U.isOpen).symm) k x)
  rw [pull_twice,pull_twice]
  congr 2
  apply ContinuousMap.ext
  intro z
  exact ((Y.chart U.isOpen).symm_apply_apply
    (project h ((X.chart U.isOpen).symm z))).symm

variable [Fintype I]
def compareOrbitTower (X : ∀ V, OrbitSpace δ τ U.toSubgroup D V)
    (T : LocalTower t I k (fun V => H1 (X V).points k))
    (maps : ∀ {V W : LocalLevel t I} {a : GroupAt ℚ_[t] I} (h : V.allows W a),
      T.pull h = pullback ((X V).translate (X W) U.isOpen h) k) :
    FiniteComparison (cohomology δ τ U.toSubgroup D k).restriction T.restriction where
  map q _ := (pullEquiv ((X (LocalLevel.principal t I q)).chart U.isOpen) k).symm.toLinearMap
  injective q _ := (pullEquiv ((X (LocalLevel.principal t I q)).chart U.isOpen) k).symm.injective
  natural := by
    intro n q a h _ _ x
    let j : (LocalLevel.principal t I n).allows (LocalLevel.principal t I q) a := h
    change _ = T.pull j _
    rw [maps j]
    exact (X _).pull_translate (X _) j x

end
end ACSP.Picard.Sim.Ball.DoubleCosets
