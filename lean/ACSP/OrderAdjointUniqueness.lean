import ACSP.OrderDegreeSquares

/-! # Recovery of quaternion conjugation from the scalar degree identity -/
namespace ACSP.Hermitian.Orders
open Module
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    (B : QuaternionModel ℚ D) (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)
set_option maxHeartbeats 2000000

include B ord in
theorem adjoint_unique (t : S →+ S) (id : t 1 = 1)
    (scalar : ∀ x, star (t x * x) = t x * x) (x : S) : t x = star x := by
  by_cases fixed : star x = x
  · obtain ⟨z,rfl⟩ := fixed_integer B S ord fixed
    rw [fixed,← mul_one (z : S),← zsmul_eq_mul,map_zsmul,id]
  let d := t x - star x
  have hd : star d = d := by
    have h := scalar (x + 1)
    rw [map_add,id,add_mul,mul_add,mul_one,one_mul,star_add,star_add,
      scalar,star_add,star_one] at h
    unfold d
    rw [star_sub,star_star]
    apply sub_eq_sub_iff_add_eq_add.mpr
    exact add_right_cancel (show star (t x) + star x + (t x*x + 1) =
        t x + x + (t x*x + 1) by
      calc
        _ = t x*x + star (t x) + (star x + 1) := by abel
        _ = t x*x + t x + (x + 1) := h
        _ = _ := by abel)
  have hdx : star (d*x) = d*x := by
    unfold d
    rw [sub_mul,star_sub,scalar,star_mul (star x) x,star_star]
  rw [star_mul,hd] at hdx
  obtain ⟨n,hn⟩ := fixed_integer B S ord hd
  have cen : d*x = x*d := by rw [hn,Int.cast_comm]
  by_cases z : d = 0
  · exact sub_eq_zero.mp z
  exact (fixed (mul_right_cancel₀ z (hdx.trans cen))).elim

end
end ACSP.Hermitian.Orders
