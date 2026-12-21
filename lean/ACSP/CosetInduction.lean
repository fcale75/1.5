import ACSP.SmoothCenter
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Compact induction of the trivial character

A vector fixed by K determines the equivariant map from the
permutation module on G/K by sending the basis vector at gK to gv.
-/
namespace ACSP.Picard.CosetInduction
noncomputable section
variable {G k V : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]
    (K : Subgroup G)
local notation "X" => G ⧸ K
local notation "M" => (G ⧸ K) →₀ k

def perm (K : Subgroup G) (k : Type) [Field k] : G →* ((G ⧸ K) →₀ k) ≃ₗ[k] ((G ⧸ K) →₀ k) where
  toFun g := Finsupp.domLCongr (MulAction.toPerm g)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | single i r =>
      rw [Finsupp.domLCongr_single]
      change Finsupp.single ((1:G) • i) r = _
      rw [one_smul]
      rfl
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | single i r =>
      rw [LinearEquiv.mul_apply,Finsupp.domLCongr_single,Finsupp.domLCongr_single,
        Finsupp.domLCongr_single]
      exact congrArg (fun j => Finsupp.single j r) (mul_smul g h i)

theorem basis (g : G) (x : X) (a : k) :
    perm K k g (Finsupp.single x a) = Finsupp.single (g • x) a :=
  by change Finsupp.domLCongr (R := k) (MulAction.toPerm g) (Finsupp.single x a) = _; rw [Finsupp.domLCongr_single]; rfl

theorem smooth [TopologicalSpace G] [IsTopologicalGroup G] (op : IsOpen (K : Set G)) :
    Smooth (perm K k) := by
  have := QuotientGroup.discreteTopology op
  intro f
  induction f using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact IsLocallyConstant.const _
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | single x r =>
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    simp only [basis]
    have lc : IsLocallyConstant (fun g : G => (QuotientGroup.mk (g*y) : X)) :=
      (IsLocallyConstant.iff_continuous _).mpr
        (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))
    exact lc.comp (fun j => Finsupp.single j r)

variable {K} (ρ : G →* V ≃ₗ[k] V) {v : V} (fix : ∀ a ∈ K, ρ a v = v)

def orbit (fix : ∀ a ∈ K, ρ a v = v) : X → V :=
  Quotient.lift (fun g : G => ρ g v) (by
    intro g h eq
    have e := fix (g⁻¹*h) (QuotientGroup.leftRel_apply.mp eq)
    calc
      ρ g v = ρ g (ρ (g⁻¹*h) v) := congrArg (ρ g) e.symm
      _ = ρ h v := by rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left])

def evaluate (fix : ∀ a ∈ K, ρ a v = v) : (M) →ₗ[k] V :=
  Finsupp.linearCombination k (orbit ρ fix)

theorem evaluate_point (g : G) (a : k) :
    evaluate ρ fix (Finsupp.single (QuotientGroup.mk g) a) = a • ρ g v :=
  by rw [evaluate,Finsupp.linearCombination_single]; rfl

theorem evaluate_equivariant (g : G) (x : M) :
    evaluate ρ fix (perm K k g x) = ρ g (evaluate ρ fix x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single x r =>
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    rw [basis,evaluate_point,map_smul]
    change evaluate ρ fix (Finsupp.single (QuotientGroup.mk (g*y)) r) = _
    rw [evaluate_point,map_mul,LinearEquiv.mul_apply]

end
end ACSP.Picard.CosetInduction
