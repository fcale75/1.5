import ACSP.CurvePoleGenerator

/-! # Addition and multiplication in the pole order filtration -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {v w : R k}

theorem order_zero (k : Type) [Field k] [CharP k 2] : order (0 : R k) = 0 := by
  simpa using order_incl (0 : k[X])

theorem order_scalar (c : k) : order (scalar k c) = 0 := by
  change order (incl k (C c)) = 0
  rw [order_incl,natDegree_C,mul_zero]

theorem order_y (k : Type) [Field k] [CharP k 2] : order (yy k) = 3 := by
  have e := order_expr (0 : k[X]) 1
  rw [norm_degree one_ne_zero] at e
  simpa [expr] using e

theorem order_add (hv : order v ≤ n) (hw : order w ≤ n) : order (v+w) ≤ n := by
  obtain ⟨A,B,rfl⟩ := represent v
  obtain ⟨U,V,rfl⟩ := represent w
  rw [order_expr,bound] at hv hw
  have e : expr A B + expr U V = expr (A+U) (B+V) := by
    simp only [expr,map_add]
    ring
  rw [e,order_expr,bound]
  exact ⟨Submodule.add_mem _ hv.1 hw.1,Submodule.add_mem _ hv.2 hw.2⟩

theorem order_sub (hv : order v ≤ n) (hw : order w ≤ n) : order (v-w) ≤ n := by
  obtain ⟨A,B,rfl⟩ := represent v
  obtain ⟨U,V,rfl⟩ := represent w
  rw [order_expr,bound] at hv hw
  have e : expr A B - expr U V = expr (A-U) (B-V) := by
    simp only [expr,map_sub]
    ring
  rw [e,order_expr,bound]
  exact ⟨Submodule.sub_mem _ hv.1 hw.1,Submodule.sub_mem _ hv.2 hw.2⟩

omit [CharP k 2] in
theorem order_prod (v w : R k) : order (v*w) ≤ order v + order w := by
  unfold order
  rw [map_mul]
  exact natDegree_mul_le

omit [CharP k 2] in
theorem order_pow (v : R k) (r : ℕ) : order (v^r) = r * order v := by
  unfold order
  rw [map_pow,natDegree_pow]

theorem order_dy (b : k) : order (dy b) ≤ 3 :=
  order_sub (order_y k).le ((order_scalar b).trans_le (by decide))

theorem dx_order (a : k) : order (dx a) = 2 := by
  simpa using order_dx a 1

theorem order_forced {m : ℕ} (ne : order v ≠ order w) (e : order (v+w) ≤ m) :
    order v ≤ m ∧ order w ≤ m := by
  have a : order v ≤ max m (order w) := by
    simpa only [add_sub_cancel_right] using
      order_sub (e.trans (le_max_left m (order w))) (le_max_right m (order w))
  have b : order w ≤ max m (order v) := by
    simpa only [add_sub_cancel_left] using
      order_sub (e.trans (le_max_left m (order v))) (le_max_right m (order v))
  omega

end
end ACSP.Inversion.HamiltonCurve.Pole
