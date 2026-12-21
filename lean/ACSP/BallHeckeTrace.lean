import ACSP.BallSingularCenter
import ACSP.ConvolutionComparison

/-! # Compatibility with geometric Hecke correspondences

On any tower with trace satisfying degree, transitivity and deck invariance,
comparison for pullbacks already identifies the path formula with push-pull. -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q n : ℕ}
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q

namespace Copies
variable {Z : Type} [TopologicalSpace Z]

variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ X D j)]
    [∀ j, IsCancelSMul Γ (Copies τ X D j)] [Fintype I]
    {A : LocalLevel t I → Type} [∀ V, AddCommGroup (A V)] [∀ V, Module k (A V)]
    {T : LocalTower t I k A} (tr : LevelTrace T)
    (f : FiniteComparison (cohomology τ X D k) T.restriction)
    (d : (cohomology τ X D k).Descent) (e : T.restriction.Descent)
    (tk : (t:k) ≠ 0)

include d e tk in
theorem singularHecke_trace (a : HeckeFunction (fullLevel t I q) k)
    (x : H1 (Base τ X D q) k) :
    f.map q (full_neat_pro q) (singularHecke a x) =
      tr.weighted q a (f.map q (full_neat_pro q) x) := by
  rw [singularHecke_eq a d,tr.weighted_eq e tk,f.intertwine d e]

attribute [local instance] ParabolicCenter.ringZ
set_option maxHeartbeats 540000 in
include d e tk in
theorem singularCenter_trace (P : ParabolicCenter t I k) (z : P.Z)
    (x : H1 (Base τ X D q) k) :
    f.map q (full_neat_pro q) (singularCenter (τ := τ) (X := X) (D := D) P q z x) =
      tr.spectralOperator P q z (f.map q (full_neat_pro q) x) := by
  unfold singularCenter LevelTrace.spectralOperator
  rw [singularHecke_eq _ d,tr.weighted_eq e tk,f.intertwine d e]

end Copies
end
end ACSP.Picard.Sim.Ball
