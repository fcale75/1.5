import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Determinant

/-! # The determinant of a permutation of theta translates -/
namespace ACSP.Arithmetic.Dihedral
open Equiv Perm Module
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def multiplier (a : (ZMod p)ˣ) : Perm (ZMod p) :=
  MulAction.toPermHom (ZMod p)ˣ (ZMod p) a

theorem generator_sign (odd : Odd p) {a : (ZMod p)ˣ}
    (gen : ∀ x, x ∈ Subgroup.zpowers a) : sign (multiplier a) = -1 := by
  have ne : a.val ≠ 1 := by
    intro e
    have one : a = 1 := Units.ext e
    obtain ⟨m,h⟩ := Subgroup.mem_zpowers_iff.mp (gen (-1))
    rw [one,one_zpow] at h
    have : Fact (2 < p) := ⟨by
      have h₂ := (Fact.out : p.Prime).two_le
      obtain ⟨t,ht⟩ := odd
      omega⟩
    exact ZMod.neg_one_ne_one (congrArg Units.val h.symm)
  have moved (x : ZMod p) : multiplier a x ≠ x ↔ x ≠ 0 := by
    change a.val * x ≠ x ↔ _
    exact ⟨fun h e => h (by rw [e,mul_zero]),fun n e =>
      ne (mul_right_cancel₀ n (e.trans (one_mul _).symm))⟩
  have cyc : (multiplier a).IsCycle := by
    refine ⟨1,(moved _).mpr one_ne_zero,?_⟩
    intro y hy
    obtain ⟨i,e⟩ := Subgroup.mem_zpowers_iff.mp (gen (Units.mk0 y ((moved y).mp hy)))
    refine ⟨i,?_⟩
    unfold multiplier
    rw [← map_zpow,e]
    exact mul_one y
  have sup : (multiplier a).support = Finset.univ.erase 0 := by
    ext x
    simp [mem_support,moved]
  rw [cyc.sign,sup,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
  obtain ⟨t,ht⟩ := odd
  have ev : Even (p - 1) := ⟨t,by omega⟩
  rw [ev.neg_one_pow]

def oneCoordinate (a : (ZMod p)ˣ) (J : Type) : Perm (J × ZMod p) :=
  Equiv.prodCongrRight fun _ => multiplier a

theorem sign_coordinate (odd : Odd p) {a : (ZMod p)ˣ}
    (gen : ∀ x, x ∈ Subgroup.zpowers a) (J : Type) [Fintype J] [DecidableEq J]
    (size : Odd (Fintype.card J)) : sign (oneCoordinate a J) = -1 := by
  rw [oneCoordinate,sign_prodCongrRight]
  simp only [generator_sign odd gen,Finset.prod_const,Finset.card_univ,size.neg_one_pow]

theorem permuted_det {I : Type} [Fintype I] [DecidableEq I] (b : Basis I k V)
    (f : V ≃ₗ[k] V) (σ : Perm I) (perm : ∀ i, f (b i) = b (σ i))
    (neg : sign σ = -1) : (LinearEquiv.det f).val = -1 := by
  have e : f.toLinearMap ∘ b = b ∘ σ := funext perm
  have t := b.det_comp f.toLinearMap b
  rw [e,AlternatingMap.map_perm,neg,b.det_self,mul_one] at t
  rw [LinearEquiv.coe_det,← t]
  simp [Units.smul_def]

end
end ACSP.Arithmetic.Dihedral
