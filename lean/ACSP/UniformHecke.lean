import ACSP.CountableLevelAction
import ACSP.SingularUniformRelations

/-! # A single Hecke operator killing the entire cohomology at one level -/
namespace ACSP.Picard.Sim.Ball.Copies
open Singular CosetInduction
noncomputable section
attribute [local instance] SpectralData.ringZ
variable {Γ I k : Type} [Group Γ] {t : ℕ} [Fact t.Prime] [Fintype I] [Field k]
    {τ : Γ →* GroupAt ℚ_[t] I} {X D : Type} [MulAction Γ X] [TopologicalSpace D] [MulAction Γ D]
    (F : Type) [Field F] [Algebra F k]
    (d : (cohomology τ X D k).Descent) (P : SpectralData t I k) (q : ℕ)
local notation "Y" => Base τ X D q
local notation "S" => cohomology τ X D k
local notation "w" => coefficients (fullLevel t I q) P.center (full_open q)

theorem kernel_by_pullbacks (z : P.Z) :
    ∃ n, ∃ h : ∀ i : (w z).support, Admits n q i.val.out,
      ∀ x : H1 Y k, d.levelAct P q z x = 0 ↔
        ∑ i : (w z).support, w z i.val • pullback (h i).proj k x = 0 := by
  obtain ⟨n,le,h,e⟩ := (d.pull_formula P q z).exists
  refine ⟨n,h,fun x => ?_⟩
  change _ ↔ ∑ i : (w z).support, w z i.val • (S).pull (h i) x = 0
  rw [← e]
  constructor
  · intro hx
    rw [hx,map_zero]
  intro hx
  apply d.inj q
  rw [← (S).inc_res le,hx,map_zero,map_zero]

theorem closed_kernel [TopologicalSpace F] [DiscreteTopology F] (z : P.Z) :
    IsClosed {u : cocycles Y F | d.levelAct P q z (changeCycle F k Y u) = 0} := by
  obtain ⟨n,h,e⟩ := kernel_by_pullbacks d P q z
  simp only [e]
  exact closed_relation F k (fun i => (h i).proj) (fun i => w z i.val)

theorem uniform_hecke [Finite F] [Countable k] (θ : P.Z →+* k)
    (kill : ∀ u : cocycles Y F, ∃ z, θ z ≠ 0 ∧ d.levelAct P q z (changeCycle F k Y u) = 0) :
    ∃ z, θ z ≠ 0 ∧ ∀ x : H1 Y k, d.levelAct P q z x = 0 := by
  let _ : TopologicalSpace F := ⊥
  have : DiscreteTopology F := discreteTopology_bot F
  have : CompactSpace (cocycles Y F) := cocycles_compact F
  obtain ⟨z,nz,hz⟩ := common_denominator θ (d.levelAct P q) (changeCycle F k Y)
    (d.countable_action P q) (closed_kernel F d P q) kill
  obtain ⟨n,h,e⟩ := kernel_by_pullbacks d P q z
  refine ⟨z,nz,fun x => (e x).mpr ?_⟩
  exact extend_relation F k (fun i => (h i).proj) (fun i => w z i.val)
    (fun u => (e _).mp (hz u)) x

end
end ACSP.Picard.Sim.Ball.Copies
