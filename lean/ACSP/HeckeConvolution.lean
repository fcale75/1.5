import ACSP.HeckeFunctions

/-! # Convolution with volume one on K

The order is chosen so that f acts on fixed vectors by the sum of
f(a) times the action of a. No division by the size of a finite quotient
of K occurs. -/
namespace ACSP.Picard.CosetInduction
open MulOpposite
noncomputable section
variable {G k : Type} [Group G] [Field k] {K : Subgroup G}
local notation "X" => G ⧸ K
local notation "M" => (G ⧸ K) →₀ k
local notation "H" => hecke K k
local notation "δ" => Finsupp.single (QuotientGroup.mk (1:G) : G ⧸ K) (1:k)

namespace HeckeFunction

theorem weights_add (f h : HeckeFunction K k) : (f+h).weights = f.weights + h.weights := by
  rw [← operator_origin,operator_add,← operator_origin f,← operator_origin h]
  rfl

theorem value_add (f h : HeckeFunction K k) (g : G) :
    (f+h).value g = f.value g + h.value g := by rw [value,weights_add]; rfl

theorem weights_one : (1 : HeckeFunction K k).weights = δ := by
  have e : (1 : HeckeFunction K k).operator = 1 := congrArg unop (map_one ringEquiv)
  rw [← operator_origin,e]
  rfl

theorem value_one (g : G) [Decidable (g ∈ K)] :
    (1 : HeckeFunction K k).value g = if g ∈ K then 1 else 0 := by
  classical
  rw [value,weights_one,Finsupp.single_apply]
  split
  · rename_i h
    rw [QuotientGroup.eq,inv_one,one_mul] at h
    rw [ite_eq_left h]
  rename_i h
  rw [QuotientGroup.eq,inv_one,one_mul] at h
  rw [ite_eq_right h]

theorem weights_mul (f h : HeckeFunction K k) :
    (f*h).weights = evaluate (perm K k) h.fixed f.weights := by
  rw [← operator_origin,operator_mul]
  change h.operator.val (f.operator.val (δ)) = _
  rw [operator_origin]
  rfl

theorem convolution (f h : HeckeFunction K k) (g : G) (s : (X) → G)
    (rep : ∀ x, QuotientGroup.mk (s x) = x) :
    (f*h).value g = ∑ x ∈ f.weights.support, f.value (s x) * h.value ((s x)⁻¹*g) := by
  let l : (M) →ₗ[k] k := Finsupp.lapply (QuotientGroup.mk g)
  change l (f*h).weights = _
  rw [weights_mul,evaluate,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  have e : orbit (perm K k) h.fixed x = perm K k (s x) h.weights :=
    congrArg (orbit (perm K k) h.fixed) (rep x).symm
  rw [map_smul,e,value,rep]
  rfl

def centerEquiv : Subring.center (HeckeFunction K k) ≃+* Subring.center (H) :=
  (Subring.centerCongr ringEquiv).trans Subring.centerToMulOpposite.symm

theorem center_operator (u : Subring.center (HeckeFunction K k)) :
    (centerEquiv u).val = u.val.operator := rfl

end HeckeFunction
end
end ACSP.Picard.CosetInduction
