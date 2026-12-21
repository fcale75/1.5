import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Basic

/-! # The mixed difference in the theorem of the cube -/
namespace ACSP.Inversion
noncomputable section

variable {M A : Type} [CommGroup M] [AddCommGroup A]

structure CubeLaw (c : M → A) : Prop where
  one : c 1 = 0
  cube : ∀ x y z, c (x*y*z) = c (x*y) + c (x*z) + c (y*z) - c x - c y - c z

namespace CubeLaw
variable {c : M → A} (h : CubeLaw c)

def mixed (c : M → A) (x y : M) := c (x*y) - c x - c y

theorem flip (x y : M) : mixed c x y = mixed c y x := by
  rw [mixed,mixed,mul_comm]
  abel

include h in
theorem add_left (x y z : M) : mixed c (x*y) z = mixed c x z + mixed c y z := by
  unfold mixed
  rw [h.cube]
  abel

include h in
theorem power_left (x y : M) (j : ℕ) : mixed c (x^j) y = j • mixed c x y := by
  induction j with
  | zero => simp [mixed,h.one]
  | succ n ih => rw [pow_succ,h.add_left,ih,succ_nsmul]

include h in
theorem translated_power (x y : M) (j : ℕ) (torsion : y^(j^2) = 1)
    (constant : c (y^j) = 0) : c ((x*y)^j) = c (x^j) := by
  have e : mixed c (x^j) (y^j) = 0 := by
    rw [h.power_left,flip,← h.power_left,← pow_mul,← pow_two,torsion]
    simp [mixed,h.one]
  rw [mixed,constant,sub_zero,sub_eq_zero] at e
  rw [mul_pow,e]

end CubeLaw
end
end ACSP.Inversion
