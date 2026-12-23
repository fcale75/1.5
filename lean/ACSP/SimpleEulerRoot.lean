import ACSP.IndexInertia

/-! # The index bound forces a simple root of the Euler polynomial -/
namespace ACSP.CurveDegree
open Polynomial Inversion.Index
noncomputable section
set_option maxHeartbeats 1600000

theorem simple_one (p : ℝ[X]) (p0 : p.eval 0 ≠ 0) (p1 : p.eval 1 = 0)
    (bound : positiveRoots p ≤ 1) :
    ∃ r : ℝ[X], p = (X - C 1) * r ∧ r.eval 1 ≠ 0 := by
  obtain ⟨r,e⟩ := (dvd_iff_isRoot.mpr (show p.IsRoot 1 from p1))
  refine ⟨r,e,?_⟩
  have nz : p ≠ 0 := by intro h; exact p0 (by rw [h,eval_zero])
  intro root
  have rn : r ≠ 0 := right_ne_zero_of_mul (e ▸ nz : (X - C 1) * r ≠ 0)
  have mem : (1 : ℝ) ∈ r.roots.filter (0 < ·) :=
    Multiset.mem_filter.mpr ⟨(mem_roots rn).mpr root,one_pos⟩
  have pos : 0 < (r.roots.filter (0 < ·)).card := Multiset.card_pos.mpr (by
    intro z
    rw [z] at mem
    exact Multiset.notMem_zero _ mem)
  unfold positiveRoots at bound
  rw [e,roots_mul (e ▸ nz),roots_X_sub_C,Multiset.filter_add,Multiset.card_add] at bound
  have eq : (({(1 : ℝ)} : Multiset ℝ).filter (0 < ·)).card = 1 := by
    rw [Multiset.filter_singleton,ite_eq_left one_pos,Multiset.card_singleton]
  omega

end
end ACSP.CurveDegree
