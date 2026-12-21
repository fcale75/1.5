import ACSP.HeckeSimplexFiber
import ACSP.BallSingularHecke

/-! # Transfer on singular H¹ by summing over all lifts through the first map -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter LocalLevel PullSystem.Descent
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q : ℕ} [Fintype I]
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
variable {a : GroupAt ℚ_[t] I}
open Copies
set_option maxHeartbeats 1100000

namespace Correspondence
variable {Z : Type} [TopologicalSpace Z]
local notation "E" => Mark τ X q a × D
local notation "Y" => Base τ X D q
local notation "W" => Middle τ X D q a
local notation "dc" => DoubleCoset.mk (fullLevel t I q) (fullLevel t I q) a
local notation "S" => Finsupp.support (HeckeFunction.weights (doubleOperator (k := k) q (dc)))
variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [ProperlyDiscontinuousSMul Γ (Copies τ X D q)] [IsCancelSMul Γ (Copies τ X D q)]

local instance : ContractibleSpace (↥unitInterval) :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩

local instance : LocallyPathConnectedSpace (↥unitInterval) :=
  Convex.locallyPathConnectedSpace _ (convex_Icc (0:ℝ) 1)

theorem transfer_cocycle (c : cocycles W k) : transfer q a c.val ∈ cocycles Y k := by
  intro s
  obtain ⟨x,g,p,rfl⟩ := exists_simplex s
  have edge (e : C(unitInterval,triangle)) :
      (simplex τ q x g p).comp e = simplex τ q x g (p.comp e) := rfl
  simp only [edge,transfer_simplex,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact c.property (upstairs τ q a x (g*(multiplier i).val) p)

def traceCycles : cocycles W k →ₗ[k] cocycles Y k where
  toFun c := ⟨transfer q a c.val,transfer_cocycle c⟩
  map_add' c d := by
    apply Subtype.ext
    funext s
    obtain ⟨x,g,p,rfl⟩ := exists_simplex s
    change transfer q a (c.val + d.val) _ = transfer q a c.val _ + transfer q a d.val _
    simp only [transfer_simplex,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' r c := by
    apply Subtype.ext
    funext s
    obtain ⟨x,g,p,rfl⟩ := exists_simplex s
    change transfer q a (r • c.val) _ = r • transfer q a c.val _
    simp only [transfer_simplex,Pi.smul_apply,Finset.smul_sum]

def tracePoints (v : W → k) (y : Y) : k :=
  transfer q a (fun p : C(unitInterval,W) => v (p 0)) (ContinuousMap.const unitInterval y)

theorem transfer_boundary (v : W → k) :
    traceCycles (Singular.boundary W k v) = Singular.boundary Y k (tracePoints v) := by
  apply Subtype.ext
  funext s
  obtain ⟨x,g,p,rfl⟩ := exists_simplex s
  have point (i : unitInterval) : ContinuousMap.const unitInterval (simplex τ q x g p i) =
      simplex τ q x g (ContinuousMap.const unitInterval (p i)) := rfl
  change transfer q a (Singular.boundary W k v).val _ =
    tracePoints v (simplex τ q x g p 1) - tracePoints v (simplex τ q x g p 0)
  simp only [tracePoints,point,transfer_simplex,← Finset.sum_sub_distrib]
  rfl

def push : H1 W k →ₗ[k] H1 Y k :=
  (Singular.boundary W k).range.liftQ
    ((Singular.boundary Y k).range.mkQ.comp traceCycles) (by
      rintro _ ⟨v,rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨tracePoints v,(transfer_boundary v).symm⟩)

theorem push_first (x : H1 Y k) :
    push (τ := τ) (X := X) (D := D) (k := k) (a := a) (q := q) (Singular.pullback (first q a) k x) = (intersection q a).group.relIndex (K) • x := by
  obtain ⟨c,rfl⟩ := (Singular.boundary Y k).range.mkQ_surjective x
  rw [← map_nsmul]
  change (Singular.boundary Y k).range.mkQ (traceCycles (Singular.pull (first q a) k c)) = _
  apply congrArg (Singular.boundary Y k).range.mkQ
  apply Subtype.ext
  funext s
  obtain ⟨x,g,p,rfl⟩ := exists_simplex s
  change transfer q a (Singular.pull (first q a) k c).val _ =
    (intersection q a).group.relIndex (K) • c.val _
  rw [transfer_simplex]
  have e (i : S) : (Singular.pull (first q a) k c).val
      (upstairs τ q a x (g*(multiplier i).val) p) = c.val (simplex τ q x g p) :=
    congrArg c.val (liftSimplex (τ := τ) x g p i).property
  simp only [e,Finset.sum_const,Finset.card_univ,intersection_degree]

def pushPull (a : G) : Module.End k (H1 Y k) :=
  push.comp (Singular.pullback (second q a) k)

theorem push_second :
    pushPull (τ := τ) (X := X) (D := D) (q := q) (k := k) a =
      singularHecke (doubleOperator q (dc)) := by
  classical
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := (Singular.boundary Y k).range.mkQ_surjective x
  change (Singular.boundary Y k).range.mkQ (traceCycles (Singular.pull (second q a) k c)) =
    (Singular.boundary Y k).range.mkQ (Copies.onCycles (doubleOperator q (dc)) c)
  apply congrArg (Singular.boundary Y k).range.mkQ
  apply Subtype.ext
  funext s
  obtain ⟨x,g,p,rfl⟩ := exists_simplex s
  change transfer q a (Singular.pull (second q a) k c).val _ =
    Copies.transform (doubleOperator q (dc)) c.val _
  rw [transfer_simplex,Copies.transform_simplex,Copies.translateSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [double_weights,ite_eq_left ((double_support (k := k) q (dc) i.val).mp i.property),one_smul]
  exact congrArg c.val (target (τ := τ) x g p i)


end Correspondence
end
end ACSP.Picard.Sim.Ball
