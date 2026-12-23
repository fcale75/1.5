import ACSP.HurwitzIntegerBall

/-!
# Six last entries suffice for the ordered triangle checks

Right multiplication by a Hurwitz unit preserves the cusp. There
is one orbit at norm two, four at norm three, and one at norm four.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

def bottom : Fin 6 → Tuple := ![(1,1,0,0),(-1,0,0,2),(1,2,2,-2),
  (-1,0,-2,2),(1,2,0,-2),(2,0,0,0)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem bottom_table :
    smallBall.all (fun v => decide (1 < norm v →
      ∃ t : Fin 6, ∃ u : Bool × Fin 12, prod v (unit u) = bottom t)) = true := by
  decide +kernel

theorem normalize_bottom (g : Linear) (h : 1 < depth g) (k : depth g ≤ 4) :
    ∃ t : Fin 6, ∃ x : Linear, point x = point g ∧ mat x 2 0 = val (bottom t) := by
  obtain ⟨p,hp⟩ := of_order (entry g 2 0)
  have e : (norm p : ℚ) = depth g := by rw [value_norm,hp,depth]
  have u : 1 < norm p := by exact_mod_cast (show (1:ℚ) < norm p by linarith)
  have v : norm p ≤ 4 := by exact_mod_cast (show (norm p:ℚ) ≤ 4 by linarith)
  have r := List.all_eq_true.mp bottom_table p (small_mem v)
  rw [decide_eq_true_eq] at r
  obtain ⟨t,l,hl⟩ := r u
  obtain ⟨d,hd,_⟩ := (signed_both l).2
  refine ⟨t,g*d,?_,?_⟩
  · rw [eq_comm,same_point,inv_mul_cancel_left,hd]; rfl
  rw [← hl,value_prod,unit_val,hp,mat_mul,hd]
  simp only [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [D]

end Tuple


end
end ACSP.Hurwitz.Arithmetic
