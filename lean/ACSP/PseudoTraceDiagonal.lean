import ACSP.PseudoTraceTwo

/-! # Recovering the diagonal entries from two translates of the trace -/
namespace ACSP.TwoLines.PseudoTrace
noncomputable section
variable {G k : Type} [Group G] [Field k] [CharZero k] {t : G → k}

structure Roots (t : G → k) (s : G) where
  u : k
  v : k
  different : u ≠ v
  sum : t s = u + v
  product : determinant t s = u * v

theorem distinct [IsAlgClosed k] (s : G) (ne : t s^2 ≠ 4 * determinant t s) :
    Nonempty (Roots t s) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (t s^2 - 4 * determinant t s)
    (by decide : 0 < 2)
  refine ⟨⟨(t s + r)/2,(t s - r)/2,?_,by ring,?_⟩⟩
  · intro e
    have z : r = 0 := by linear_combination e
    apply ne
    rw [z] at hr
    linear_combination -hr
  · linear_combination hr / 4

namespace Roots
variable {s : G} (r : Roots t s) (h : PseudoTrace t)

def a (x : G) := (t (s*x) - r.v * t x) / (r.u-r.v)
def b (x : G) := t x - r.a x

def defect (x y : G) := r.a (x*y) - r.a x * r.a y

omit [CharZero k] in
theorem add (x : G) : r.a x + r.b x = t x := by unfold b; ring

omit [CharZero k] in
theorem equation (x : G) :
    (r.u-r.v)*r.a x = t (s*x) - r.v * t x := by
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr r.different)

include h in
omit [CharZero k] in
theorem one_a : r.a 1 = 1 := by
  unfold a
  rw [mul_one,h.two,r.sum]
  exact (div_eq_iff (sub_ne_zero.mpr r.different)).mpr (by ring)

include h in
omit [CharZero k] in
theorem one_b : r.b 1 = 1 := by rw [b,r.one_a h,h.two]; ring

include h in
theorem left_a (x : G) : r.a (s*x) = r.u * r.a x := by
  unfold a
  rw [← mul_assoc,h.recurrence,r.sum,r.product]
  ring

include h in
theorem right_a (x : G) : r.a (x*s) = r.u * r.a x := by
  rw [← r.left_a h]
  unfold a
  rw [← mul_assoc,h.cyclic (s*x) s,h.cyclic x s]

include h in
theorem left_b (x : G) : r.b (s*x) = r.v * r.b x := by
  rw [b,b,r.left_a h]
  linear_combination -r.equation x

include h in
theorem right_b (x : G) : r.b (x*s) = r.v * r.b x := by
  rw [← r.left_b h,b,b,r.right_a h,r.left_a h,h.cyclic x s]

include h in
omit [CharZero k] in
theorem reverse (x y : G) : r.b (x*y) = r.b x * r.b y + r.defect y x := by
  have tr := h.triple s x y
  rw [mul_assoc,mul_assoc,r.sum] at tr
  apply mul_left_cancel₀ (sub_ne_zero.mpr r.different)
  unfold b defect
  linear_combination -tr - r.equation (x*y) - r.equation (y*x) +
    t x * r.equation y + t y * r.equation x + r.v * h.cyclic y x

end Roots
end
end ACSP.TwoLines.PseudoTrace
