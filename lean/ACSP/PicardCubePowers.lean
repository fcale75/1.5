import ACSP.PicardCubeDifference
import Mathlib.Tactic.Ring

/-! # The multiplication formula for a symmetric class, including even multiples -/
namespace ACSP.Inversion.CubeLaw
variable {M A : Type} [CommGroup M] [AddCommGroup A] {c : M → A} (h : CubeLaw c)

include h in
theorem diagonal (x : M) (symm : c x⁻¹ = c x) :
    mixed c x x = c x + c x := by
  have e := h.cube x x⁻¹ x
  rw [mul_inv_cancel,one_mul,inv_mul_cancel,h.one,symm] at e
  unfold mixed
  calc
    _ = (0 + c (x*x) + 0 - c x - c x - c x) + c x := by abel
    _ = _ := by rw [← e]

include h in
theorem symmetric_power (x : M) (symm : c x⁻¹ = c x) (n : ℕ) :
    c (x^n) = n^2 • c x := by
  induction n with
  | zero => simp [h.one]
  | succ n ih =>
    have eq := h.power_left x x n
    rw [h.diagonal x symm,mixed,ih,nsmul_add] at eq
    rw [pow_succ,show (n+1)^2 = n^2+n+n+1 by ring,add_nsmul,add_nsmul,add_nsmul,one_nsmul]
    calc
      _ = (c (x^n*x) - n^2 • c x - c x) + n^2 • c x + c x := by abel
      _ = _ := by rw [eq]; abel

end ACSP.Inversion.CubeLaw
