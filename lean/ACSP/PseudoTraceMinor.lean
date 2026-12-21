import ACSP.PseudoTraceDiagonal

/-! # Rank one of the difference a(xy) − a(x)a(y)

Inserting s between x and y separates the two terms in the
multiplication rule. Associativity then forces every two-row minor
of the difference to vanish. -/
namespace ACSP.TwoLines.PseudoTrace.Roots
noncomputable section
variable {G k : Type} [Group G] [Field k] {t : G → k} {s : G}
    (r : Roots t s) (h : PseudoTrace t)

theorem forward (x y : G) : r.a (x*y) = r.a x * r.a y + r.defect x y := by
  unfold defect
  ring

theorem associate (x y z : G) :
    r.defect x (y*z) = r.defect (x*y) z + r.defect x y * r.a z - r.a x * r.defect y z := by
  unfold defect
  rw [mul_assoc]
  ring

variable [CharZero k]
include h

theorem inside (x y : G) : r.defect (x*s) y = r.v * r.defect x y := by
  have eq := r.reverse h y (x*s)
  rw [← mul_assoc,r.right_b h,r.right_b h,r.reverse h y x] at eq
  linear_combination -eq

theorem insert (x y z : G) : r.defect (x*s*y) z =
    r.u * r.defect (x*y) z + (r.v-r.u) * r.defect x z * r.b y := by
  have eq := r.reverse h z (x*s*y)
  rw [← mul_assoc,← mul_assoc,r.reverse h (z*x*s) y,r.reverse h (x*s) y,
    r.right_b h,r.right_b h] at eq
  have second (w : G) : r.defect y (w*s) = r.u * r.defect y w := by
    unfold defect
    rw [← mul_assoc,r.right_a h,r.right_a h]
    ring
  rw [second,second,r.reverse h z x] at eq
  have eq' := r.reverse h z (x*y)
  rw [← mul_assoc,r.reverse h (z*x) y,r.reverse h x y,r.reverse h z x] at eq'
  linear_combination r.u * eq' - eq

theorem right_product (x y z : G) :
    r.defect x (y*z) = r.defect x y * r.a z + r.defect x z * r.b y := by
  have eq := r.associate (x*s) y z
  rw [r.inside h,r.insert h,r.inside h,r.right_a h] at eq
  apply mul_left_cancel₀ (sub_ne_zero.mpr r.different)
  linear_combination r.u * r.associate x y z - eq

theorem left_product (x y z : G) :
    r.defect (x*y) z = r.a x * r.defect y z + r.b y * r.defect x z := by
  linear_combination r.right_product h x y z - r.associate x y z

theorem minor (x y z w : G) :
    r.defect x y * r.defect z w = r.defect x w * r.defect z y := by
  have eq := congrArg (fun g => r.defect g w) (mul_assoc x y z)
  rw [r.left_product h (x*y) z,r.left_product h x (y*z),r.forward x y,
    r.reverse h y z,r.left_product h x y,r.left_product h y z] at eq
  linear_combination eq

end
end ACSP.TwoLines.PseudoTrace.Roots
