import ACSP.HeckeConvolution
import ACSP.HeckeSeparation
import ACSP.BettiHecke

/-! # The convolution action at finite level

After restriction to a sufficiently deep level, the action is the
weighted sum of the pullbacks indexed by the cosets in the support. -/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (q : ℕ)
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
local notation "M" => ((G) ⧸ K) →₀ k
local notation "H" => hecke (K) k
local notation "δ" => origin t I k q


local notation "F" => HeckeFunction (K) k

def convolutionAction : (F) →+* Module.End k (B q) where
  toFun f := d.heckeOp q f.operator
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply d.inj q
    change S.inc q (d.operate q (0 : F).operator x) = S.inc q 0
    rw [d.apply_operate,show (0 : F).operator = 0 from
      congrArg MulOpposite.unop (map_zero HeckeFunction.ringEquiv),map_zero]
    exact map_zero _
  map_one' := by
    apply LinearMap.ext
    intro x
    apply d.inj q
    change S.inc q (d.operate q (1 : F).operator x) = S.inc q x
    rw [d.apply_operate,show (1 : F).operator = 1 from
      congrArg MulOpposite.unop (map_one HeckeFunction.ringEquiv)]
    exact orbit_origin (S := S) q x
  map_add' := by
    intro z w
    apply LinearMap.ext
    intro x
    apply d.inj q
    change S.inc q (d.operate q (z+w).operator x) =
      S.inc q (d.operate q z.operator x + d.operate q w.operator x)
    rw [map_add,HeckeFunction.operator_add,d.apply_operate,d.apply_operate,d.apply_operate]
    exact map_add _ _ _
  map_mul' := by
    intro f h
    rw [HeckeFunction.operator_mul,d.reversed]

theorem pull_convolution (f : F) :
    ∀ᶠ n in atTop, ∃ e : q ≤ n,
      ∃ h : ∀ i : f.weights.support, Admits n q i.val.out,
        ∀ x, S.res q n e (d.convolutionAction q f x) =
          ∑ i : f.weights.support, f.weights i.val • S.pull (h i) x := by
  have common : ∀ᶠ n in atTop, ∀ i : f.weights.support, Admits n q i.val.out :=
    eventually_all.mpr fun i => Admits.deep q i.val.out
  filter_upwards [eventually_ge_atTop q,common] with n e h
  refine ⟨e,h,fun x => d.inj n ?_⟩
  rw [S.inc_res,map_sum]
  have fix (a : G) (ha : a ∈ K) : S.rep a (S.inc q x) = S.inc q x := S.fixed ha _
  change S.inc q (d.operate q f.operator x) = _
  rw [d.apply_operate]
  change evaluate S.rep fix (f.operator.val (Finsupp.single (QuotientGroup.mk (1:G)) 1)) = _
  rw [HeckeFunction.operator_origin,finite_evaluation q S.rep fix]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← S.apply_inc (h i)]
  rfl

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
