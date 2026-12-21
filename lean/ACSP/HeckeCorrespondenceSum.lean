import ACSP.HeckePushPull

/-! # Linear extension from single correspondences to the full Hecke algebra -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {q n : ℕ} {g : GroupAt ℚ_[t] I}
local notation "G" => GroupAt ℚ_[t] I
local notation "K" q => fullLevel t I q
local notation "P" q => LocalLevel.principal t I q
open PullSystem.Descent LocalLevel
local notation "L" q:max g:max => LocalLevel.intersection q g
local notation "dc" q:max g:max => DoubleCoset.mk (fullLevel t I q) (fullLevel t I q) g
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    {T : LocalTower t I k A}

local notation "H" q => HeckeFunction (fullLevel t I q) k

theorem expand_weights (q : ℕ) (f : H q) :
    f.weights = ∑ c ∈ f.doubleWeights.support, f.doubleWeights c •
      (doubleOperator (k := k) q c).weights := by
  classical
  ext x
  let u := HeckeFunction.classOf (K q) x
  have val : f.doubleWeights u = f.weights x := HeckeFunction.doubleValue_class f x
  let l := Finsupp.lapply (R := k) (M := k) x
  change f.weights x = l _
  rw [map_sum,Finset.sum_eq_single u]
  · rw [map_smul]
    change _ = f.doubleWeights u * (doubleOperator (k := k) q u).weights x
    rw [double_weights,ite_eq_left (rfl : HeckeFunction.classOf (K q) x = u),mul_one,val]
  · intro c _ ne
    rw [map_smul]
    change f.doubleWeights c * (doubleOperator (k := k) q c).weights x = 0
    rw [double_weights,ite_eq_right (Ne.symm ne),mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h,zero_smul,map_zero]

namespace LevelTrace
variable (tr : LevelTrace T) (d : T.restriction.Descent)

def weighted (q : ℕ) (f : H q) : Module.End k (A (P q)) :=
  ∑ c ∈ f.doubleWeights.support, f.doubleWeights c • tr.correspondence q c.out

theorem convolution_inc (q : ℕ) (f : H q) (x : A (P q)) :
    T.restriction.inc q (d.convolutionAction q f x) =
      orbitMap T.restriction q x f.weights := by
  change T.restriction.inc q (d.operate q f.operator x) = _
  rw [d.apply_operate]
  exact congrArg (orbitMap T.restriction q x) (HeckeFunction.operator_origin f)

theorem weighted_eq (tk : (t:k) ≠ 0) (q : ℕ) (f : H q) :
    tr.weighted q f = d.convolutionAction q f := by
  apply LinearMap.ext
  intro x
  apply d.inj q
  rw [convolution_inc,expand_weights,weighted,LinearMap.sum_apply,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro c _
  have eq := tr.push_pull d tk q c.out x
  rw [DoubleCoset.out_eq'] at eq
  rw [LinearMap.smul_apply,map_smul,map_smul,← eq,convolution_inc]

end LevelTrace
end
end ACSP.Picard.Sim.Ball
