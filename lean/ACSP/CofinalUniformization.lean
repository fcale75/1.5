import ACSP.UniformizationCharts
import ACSP.AnalyticVanishing

/-! # Comparing the infinite towers with charts only below a fixed open subgroup -/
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

variable [Fintype I] (e : H ≃ₜ* R × GroupAt ℚ_[t] I)
    (U : OpenSubgroup R) (cp : IsCompact (U : Set R)) {k : Type} [Field k]
local notation "P" q => LocalLevel.principal t I q
local notation "L" q => levelAt e U cp (LocalLevel.principal t I q)

def Uniformizes.deepComparison (law : T.functorial) (k : Type) [Field k] (m : ℕ)
    (small : ∀ q, m ≤ q → (L q).group ≤ u.bound.toSubgroup) :
    CofinalComparison m (analyticCohomology ι D e U cp k).restriction
      (T.cohomology e U cp law k).restriction where
  map q h := (pullEquiv (u.identify (K := L q) (small q h)) k).symm.toLinearMap
  inj q h := (pullEquiv (u.identify (K := L q) (small q h)) k).symm.injective
  natural := by
    intro n q a h hn hq x
    let j : (P n).allows (P q) a := h
    exact u.identify_pull (J := L n) (K := L q) (small n hn) (small q hq)
      (permits_local e U cp j) x

def BettiTower.towerVanishing (T : BettiTower H) (law : T.functorial)
    (e : H ≃ₜ* R × GroupAt ℚ_[t] I) (C : ParabolicCenter t I k) : Prop :=
  ∃ W : OpenSubgroup R, ∀ U : OpenSubgroup R, U ≤ W → ∀ cp : IsCompact (U : Set R),
    (T.cohomology e U cp law k).genericZero C

include u in
theorem Uniformizes.analytic_zero (law : T.functorial) (C : ParabolicCenter t I k)
    (v : T.towerVanishing law e C) : analyticVanishing ι D e C := by
  obtain ⟨W,van⟩ := v
  let N := OpenSubgroup.comap e.symm.toMulEquiv.toMonoidHom e.symm.continuous u.bound
  obtain ⟨B,deep⟩ := product_refinement N
  obtain ⟨m,hm⟩ := eventually_atTop.1 deep
  refine ⟨B ⊓ W,?_⟩
  intro V le cv
  have small (q : ℕ) (hq : m ≤ q) :
      (levelAt e V cv (P q)).group ≤ u.bound.toSubgroup := by
    intro x hx
    have h : e x ∈ B.toSubgroup.prod (fullLevel t I q) :=
      ⟨(le hx.1).1,hx.2⟩
    have z : e.symm (e x) ∈ u.bound := hm q hq h
    rwa [e.symm_apply_apply] at z
  exact (u.deepComparison e V cv law k m small).genericZero C
    (van V (le_trans le inf_le_right) cv)

end
end ACSP.Picard.Sim.Ball.DoubleCosets
