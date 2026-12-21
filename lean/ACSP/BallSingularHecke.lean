import ACSP.BallHeckeCochains

/-! # The Hecke sum on ordinary singular H¹

The three edges use the same lift of the triangle. A function on points
is transformed by applying the same finite sum to constant paths. -/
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
    [ProperlyDiscontinuousSMul Γ (Copies τ X D q)] [IsCancelSMul Γ (Copies τ X D q)]

variable (f : HeckeFunction (fullLevel t I q) k)
local notation "Y" => Base τ X D q

local instance : ContractibleSpace (↥unitInterval) :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩

local instance : LocallyPathConnectedSpace (↥unitInterval) :=
  Convex.locallyPathConnectedSpace _ (convex_Icc (0:ℝ) 1)

theorem transform_cocycle (c : cocycles Y k) : transform f c.val ∈ cocycles Y k := by
  intro s
  obtain ⟨x,g,p,rfl⟩ := exists_simplex s
  have edge (e : C(unitInterval,triangle)) :
      (simplex τ q x g p).comp e = simplex τ q x g (p.comp e) := rfl
  simp only [edge,transform_simplex,translateSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_add]
  exact congrArg (fun a : k => f.weights i.val • a)
    (c.property (simplex τ q x (g*i.val.out) p))

def onCycles : cocycles Y k →ₗ[k] cocycles Y k where
  toFun c := ⟨transform f c.val,transform_cocycle f c⟩
  map_add' c d := by
    apply Subtype.ext
    funext s
    obtain ⟨x,g,p,rfl⟩ := exists_simplex s
    change transform f (c.val + d.val) _ = transform f c.val _ + transform f d.val _
    simp only [transform_simplex,translateSum,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' a c := by
    apply Subtype.ext
    funext s
    obtain ⟨x,g,p,rfl⟩ := exists_simplex s
    change transform f (a • c.val) _ = a • transform f c.val _
    simp only [transform_simplex,translateSum,Pi.smul_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

def onPoints (v : Y → k) (y : Y) : k :=
  transform f (fun p : C(unitInterval,Y) => v (p 0)) (ContinuousMap.const unitInterval y)

theorem transform_boundary (v : Y → k) :
    onCycles f (Singular.boundary Y k v) = Singular.boundary Y k (onPoints f v) := by
  apply Subtype.ext
  funext s
  obtain ⟨x,g,p,rfl⟩ := exists_simplex s
  have point (i : unitInterval) : ContinuousMap.const unitInterval (simplex τ q x g p i) =
      simplex τ q x g (ContinuousMap.const unitInterval (p i)) := rfl
  change transform f (Singular.boundary Y k v).val _ =
    onPoints f v (simplex τ q x g p 1) - onPoints f v (simplex τ q x g p 0)
  simp only [onPoints,point,transform_simplex,translateSum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_sub]
  rfl

def singularHecke : Module.End k (H1 Y k) :=
  (Singular.boundary Y k).range.liftQ
    ((Singular.boundary Y k).range.mkQ.comp (onCycles f)) (by
      rintro _ ⟨v,rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨onPoints f v,(transform_boundary f v).symm⟩)

theorem singularHecke_mk (c : cocycles Y k) :
    singularHecke f ((Singular.boundary Y k).range.mkQ c) =
    (Singular.boundary Y k).range.mkQ (onCycles f c) := rfl

end Copies
end
end ACSP.Picard.Sim.Ball
