import ACSP.DihedralMinusPlane
import ACSP.DihedralRowsAdd
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A nontrivial square-zero displacement supported on a plane has rank one -/
namespace ACSP.Sp.RankOne
open Matrix Module
open scoped Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

theorem shear_line [CharZero K] (r g : GroupSp I K) (ng : g ≠ 1)
    (sq : r * r = 1) (tr : r.val.trace - (1 : GroupSp I K).val.trace = -4)
    (left : g.val + (r*g).val = (1 : GroupSp I K).val + r.val)
    (right : g.val + (g*r).val = (1 : GroupSp I K).val + r.val)
    (unip : g.val + g.val = (1 : GroupSp I K).val + (g*g).val) :
    ∃ u : Vec I K, u ≠ 0 ∧ ∀ z, ∃ a : K, a • u = act g z - z := by
  let N := Matrix.toLin' g.val - (LinearMap.id : Vec I K →ₗ[K] Vec I K)
  have n (z) : N z = act g z - z := rfl
  have sub : LinearMap.range N ≤ negativeSpace r := by
    rintro _ ⟨z,rfl⟩
    have e := (matrix_sum_iff _ _ _ _).mp left z
    rw [act_mul,act_one] at e
    rw [negative_iff,n,act_sub]
    rw [show act r (act g z) = z + act r z - act g z from eq_sub_of_add_eq' e]
    abel
  have nil (z) : N (N z) = 0 := by
    have e := (matrix_sum_iff _ _ _ _).mp unip z
    rw [act_mul,act_one] at e
    rw [n,n,act_sub,show act g (act g z) = act g z + act g z - z from eq_sub_of_add_eq' e.symm]
    abel
  have proper : LinearMap.range N < negativeSpace r := by
    refine lt_of_le_not_ge sub (fun le => ng (eq_of_act fun z => ?_))
    have e := (matrix_sum_iff _ _ _ _).mp right z
    rw [act_mul,act_one] at e
    obtain ⟨v,hv⟩ := le (show z - act r z ∈ negativeSpace r by
      rw [negative_iff,act_sub,← act_mul,sq,act_one,neg_sub])
    have k := nil v
    rw [hv,n,act_sub,show act g (act r z) = z + act r z - act g z from eq_sub_of_add_eq' e] at k
    rw [act_one,← sub_eq_zero]
    apply (smul_eq_zero.mp (show (2:K) • (act g z - z) = 0 by
      rw [two_smul]
      convert k using 1
      abel)).resolve_left (by norm_num)
  have small := Submodule.finrank_lt_finrank_of_lt proper
  rw [negative_two r sq tr] at small
  obtain ⟨z,hz⟩ : ∃ z, N z ≠ 0 := by
    by_contra! h
    exact ng (eq_of_act fun z => by rw [act_one]; exact sub_eq_zero.mp (h z))
  have e : Submodule.span K {N z} = LinearMap.range N :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by rintro _ (rfl : _ = N z); exact ⟨z,rfl⟩))
      (by rw [finrank_span_singleton hz]; omega)
  refine ⟨N z,hz,fun v => Submodule.mem_span_singleton.mp ?_⟩
  rw [e]
  exact ⟨v,rfl⟩

end
end ACSP.Sp.RankOne
