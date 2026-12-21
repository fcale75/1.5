import ACSP.BallSingularHecke

/-! # On a deep principal cover each term is an ordinary pullback -/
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
    [∀ j, IsCancelSMul Γ (Copies τ X D j)]
    (f : HeckeFunction (fullLevel t I q) k)
local notation "Y" n => Base τ X D n

local instance : ContractibleSpace (↥unitInterval) :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩
local instance : LocallyPathConnectedSpace (↥unitInterval) :=
  Convex.locallyPathConnectedSpace _ (convex_Icc (0:ℝ) 1)

theorem onCycles_pull (e : q ≤ n)
    (h : ∀ i : f.weights.support, Admits n q i.val.out) (c : cocycles (Y q) k) :
    Singular.pull ((Admits.refine e).proj (τ := τ) (X := X) (D := D)) k (onCycles f c) =
      ∑ i : f.weights.support, f.weights i.val • Singular.pull ((h i).proj (τ := τ) (X := X) (D := D)) k c := by
  apply Subtype.ext
  funext s
  obtain ⟨x,g,p,rfl⟩ := exists_simplex s
  let ev : cocycles (Y n) k →ₗ[k] k :=
    (LinearMap.proj (simplex τ n x g p)).comp (cocycles (Y n) k).subtype
  change transform f c.val (((Admits.refine e).proj (τ := τ) (X := X) (D := D)).comp (simplex τ n x g p)) = ev _
  rw [simplex_project,mul_one,transform_simplex,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

theorem singularHecke_pull (e : q ≤ n)
    (h : ∀ i : f.weights.support, Admits n q i.val.out) (v : H1 (Y q) k) :
    (cohomology τ X D k).res q n e (singularHecke f v) =
      ∑ i : f.weights.support, f.weights i.val • (cohomology τ X D k).pull (h i) v := by
  obtain ⟨c,rfl⟩ := (Singular.boundary (Y q) k).range.mkQ_surjective v
  change (Singular.boundary (Y n) k).range.mkQ (Singular.pull ((Admits.refine e).proj (τ := τ) (X := X) (D := D)) k (onCycles f c)) = _
  rw [onCycles_pull f e h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

variable [Fintype I] (d : (cohomology τ X D k).Descent)

set_option maxHeartbeats 1800000 in
include d in
theorem singularHecke_eq :
    singularHecke (τ := τ) (X := X) (D := D) f = d.convolutionAction q f := by
  have ev := PullSystem.Descent.pull_convolution (S := cohomology τ X D k) d q f
  obtain ⟨m,hm⟩ := Filter.Eventually.exists ev
  obtain ⟨e,h,eq⟩ := hm
  apply LinearMap.ext
  intro x
  apply d.inj q
  rw [← (cohomology τ X D k).inc_res e,← (cohomology τ X D k).inc_res e (d.convolutionAction q f x),eq,
    singularHecke_pull f e h]

end Copies
end
end ACSP.Picard.Sim.Ball
