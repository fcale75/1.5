import ACSP.UnramifiedBinary
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Comparing two irreducible quadratics in characteristic two -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 2]

theorem residue_difference {T N : k} (good : ∀ x : k, x^2 - T*x + N ≠ 0)
    (cube : ∀ x : k, x^2 - x + 1 ≠ 0) :
    ∃ x : k, x^2 - T*x = N - T^2 := by
  have nt : T ≠ 0 := by
    intro z
    obtain ⟨r,h⟩ := (isSquare_iff_exists_sq _).mp
      (FiniteField.isSquare_of_char_two (ringChar.eq k 2) (-N))
    exact good r (by rw [z]; linear_combination -h)
  let f : k →+ k := (frobenius k 2).toAddMonoidHom - AddMonoidHom.mulLeft T
  have value (x : k) : f x = x^2 - T*x := rfl
  have ker (x : k) : x ∈ f.ker ↔ x = 0 ∨ x = T := by
    rw [AddMonoidHom.mem_ker,value,show x^2-T*x = x*(x-T) by ring,mul_eq_zero,sub_eq_zero]
  have card : Nat.card f.ker = 2 := by
    apply (Nat.card_eq_two_iff' 0).mpr
    let t : f.ker := ⟨T,(ker _).mpr (Or.inr rfl)⟩
    refine ⟨t,fun e => nt (congrArg Subtype.val e),fun x nx => Subtype.ext ?_⟩
    exact ((ker x.val).mp x.property).resolve_left (fun e => nx (Subtype.ext e))
  have two : Nat.card (k ⧸ f.range) = 2 := by
    have e : f.ker.index = Nat.card f.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
    have h := f.ker.card_mul_index
    rw [e,card,mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := f.range))
      (f.range.card_mul_index.trans h.symm)
  let π := QuotientAddGroup.mk' f.range
  have outside {a : k} (h : ∀ x : k, x^2 - T*x + a ≠ 0) : π a ≠ 0 := by
    intro e
    have m : a ∈ f.range := (QuotientAddGroup.eq_zero_iff _).mp e
    obtain ⟨x,hx⟩ := AddMonoidHom.mem_range.mp (f.range.neg_mem m)
    exact h x ((value x).symm ▸ (show f x + a = 0 by rw [hx,neg_add_cancel]))
  have e : π N = π (T^2) := by
    apply ((Nat.card_eq_two_iff' 0).mp two).unique (outside good)
    apply outside
    intro x h
    apply cube (x/T)
    field_simp
    linear_combination h
  have sub : N - T^2 ∈ f.range :=
    (QuotientAddGroup.eq_zero_iff _).mp (show π (N-T^2) = 0 by rw [map_sub,e,sub_self])
  exact AddMonoidHom.mem_range.mp sub

end
end ACSP.LocalQuaternion

