import ACSP.HurwitzPrimeAtTwo

/-! # Recovering the four coordinates from a split matrix -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
variable {F : Type} [Field F]
namespace Splitting
variable (S : Splitting F)

include S in
theorem entries_zero {a b c d : F}
    (m : a + S.r*c + S.s*d = 0) (n : b + S.s*c - S.r*d = 0)
    (u : -b + S.s*c - S.r*d = 0) (v : a - S.r*c - S.s*d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have two : (2:F) ≠ 0 := left_ne_zero_of_mul_eq_one S.twice
  have e : S.r*c+S.s*d = 0 := by
    apply (mul_eq_zero.mp (show 2*(S.r*c+S.s*d) = 0 by linear_combination m - v)).resolve_left two
  have f : S.s*c-S.r*d = 0 := by
    apply (mul_eq_zero.mp (show 2*(S.s*c-S.r*d) = 0 by linear_combination n + u)).resolve_left two
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination m - e
  · linear_combination n - f
  · linear_combination c * S.norm - S.r * e - S.s * f
  · linear_combination d * S.norm - S.s * e + S.r * f

theorem image_kernel (a b c d : ℤ) :
    S.image (a,b,c,d) = 0 ↔ (a:F) = 0 ∧ (b:F) = 0 ∧ (c:F) = 0 ∧ (d:F) = 0 := by
  constructor
  · intro h
    have entry (i j : Fin 2) : S.image (a,b,c,d) i j = 0 :=
      congrArg (fun A => A i j) h
    obtain ⟨ha,hb,hc,hd⟩ := S.entries_zero
      (a := (a:F)+d*S.half) (b := (b:F)+d*S.half)
      (c := (c:F)+d*S.half) (d := (d:F)*S.half)
      (entry 0 0) (entry 0 1) (entry 1 0) (entry 1 1)
    rw [hd,add_zero] at ha hb hc
    exact ⟨ha,hb,hc,(mul_eq_zero.mp hd).resolve_right (right_ne_zero_of_mul_eq_one S.twice)⟩
  rintro ⟨ha,hb,hc,hd⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [image,ha,hb,hc,hd]

end Splitting

end
end ACSP.Hurwitz.Arithmetic
