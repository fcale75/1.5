import ACSP.HeckeCenterAction
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.Ring.Opposite

/-! # Hecke functions and equivariant endomorphisms

A Hecke function is a finitely supported function on G/K invariant
under K on the left. It gives the image of [K] under an equivariant
endomorphism. The opposite ring gives the usual order of convolution. -/
namespace ACSP.Picard.CosetInduction
open MulOpposite
noncomputable section
variable {G k : Type} [Group G] [Field k] {K : Subgroup G}
local notation "X" => G ⧸ K
local notation "M" => (G ⧸ K) →₀ k
local notation "H" => hecke K k
local notation "δ" => Finsupp.single (QuotientGroup.mk (1:G) : G ⧸ K) (1:k)


structure HeckeFunction (K : Subgroup G) (k : Type) [Field k] where
  weights : (G ⧸ K) →₀ k
  fixed : ∀ g ∈ K, perm K k g weights = weights

namespace HeckeFunction
def value (f : HeckeFunction K k) (x : G) : k := f.weights (QuotientGroup.mk x)

theorem translate_apply (a x : G) (v : M) :
    perm K k a v (QuotientGroup.mk x) = v (QuotientGroup.mk (a⁻¹*x)) := rfl

theorem left (f : HeckeFunction K k) (x : G) {a : G} (ha : a ∈ K) :
    f.value (a*x) = f.value x := by
  have h := DFunLike.congr_fun (f.fixed _ (K.inv_mem ha)) (QuotientGroup.mk x)
  rwa [translate_apply,inv_inv] at h

theorem right (f : HeckeFunction K k) (x : G) {a : G} (ha : a ∈ K) :
    f.value (x*a) = f.value x :=
  congrArg f.weights (QuotientGroup.mk_mul_of_mem x ha)

def operator (f : HeckeFunction K k) : H :=
  ⟨evaluate (perm K k) f.fixed,evaluate_equivariant _ _⟩

theorem operator_origin (f : HeckeFunction K k) : f.operator.val (δ) = f.weights := by
  unfold operator
  simp only [evaluate_point,map_one,one_smul]
  rfl

def ofOperator (u : H) : HeckeFunction K k where
  weights := u.val (δ)
  fixed := by
    intro g hg
    rw [← u.property,basis]
    have h : g • (QuotientGroup.mk (1:G) : X) = QuotientGroup.mk (1:G) := by
      change (QuotientGroup.mk (g*1) : X) = _
      rw [mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]
      exact hg
    rw [h]

theorem operator_ofOperator (u : H) : (ofOperator u).operator = u := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single i a =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective i
    change evaluate (perm K k) (ofOperator u).fixed (Finsupp.single (QuotientGroup.mk g) a) = _
    rw [evaluate_point]
    change a • perm K k g (u.val (δ)) = _
    rw [← u.property,← map_smul,basis,Finsupp.smul_single,smul_eq_mul,mul_one]
    change u.val (Finsupp.single (QuotientGroup.mk (g*1)) a) = _
    rw [mul_one]

def equiv : HeckeFunction K k ≃ (H)ᵐᵒᵖ where
  toFun f := op f.operator
  invFun u := ofOperator u.unop
  left_inv f := by
    have h : Function.Injective (weights (K := K) (k := k)) := by
      rintro ⟨v,hv⟩ ⟨w,hw⟩ eq
      cases (show v = w from eq)
      rfl
    exact h (operator_origin f)
  right_inv u := congrArg op (operator_ofOperator u.unop)

instance : Ring (HeckeFunction K k) := equiv.ring

def ringEquiv : HeckeFunction K k ≃+* (H)ᵐᵒᵖ := equiv.ringEquiv

theorem operator_mul (f g : HeckeFunction K k) :
    (f*g).operator = g.operator * f.operator :=
  congrArg unop (map_mul ringEquiv f g)

theorem operator_add (f g : HeckeFunction K k) :
    (f+g).operator = f.operator + g.operator :=
  congrArg unop (map_add ringEquiv f g)

end HeckeFunction
end
end ACSP.Picard.CosetInduction
