import ACSP.CurvePolynomialFifth

/-! # A quadratic and a cubic cannot parametrize the affine curve

The coefficient of degree five forces the quadratic to be constant
or injective. Neither is possible for the abscissa. -/
namespace ACSP.Inversion.HamiltonCurve
open Polynomial WeierstrassCurve
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 2000000

theorem no_parameter [IsAlgClosed k] (a b c d e f g : k)
    (par : ∀ x y : k, (E k).toAffine.Nonsingular x y → ∃ t : k,
      a*t^2 + b*t + c = x ∧ d*t^3 + e*t^2 + f*t + g = y) : False := by
  let u : k[X] := C a * X^2 + C b * X + C c
  let v : k[X] := C d * X^3 + C e * X^2 + C f * X + C g
  choose y hy using all_x (k := k)
  choose t ht using fun x => par x (y x) (hy x)
  have ex (x : k) : u.eval (t x) = x := by simpa [u] using (ht x).1
  have ey (x : k) : v.eval (t x) = y x := by simpa [v] using (ht x).2
  have inj : Function.Injective t := Function.LeftInverse.injective (g := fun z => u.eval z) ex
  have eq : v^2 + v = u^3 := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨x,rfl⟩
    change eval _ _ = eval _ _
    rw [eval_add,eval_pow,eval_pow,ex,ey]
    exact (equation x _).mp (hy x).1
  obtain ⟨s,hs,ys⟩ := par 0 0 (Affine.equation_iff_nonsingular.mp
    ((equation _ _).mpr (by simp)))
  obtain ⟨r,hr,yr⟩ := par 0 1 (Affine.equation_iff_nonsingular.mp
    ((equation _ _).mpr (by simp [CharTwo.add_self_eq_zero])))
  have ne : s ≠ r := by intro h; subst r; exact zero_ne_one (ys.symm.trans yr)
  have same := add_right_cancel (hs.trans hr.symm)
  have ab : a = 0 ∧ b = 0 := by
    rcases fifth_coefficient a b c d e f g eq with ha|hb
    · rw [ha,zero_mul,zero_add,zero_mul,zero_add] at same
      exact ⟨ha,by by_contra h; exact ne (mul_left_cancel₀ h same)⟩
    · rw [hb,zero_mul,add_zero,zero_mul,add_zero] at same
      refine ⟨?_,hb⟩
      by_contra h
      have sq := mul_left_cancel₀ h same
      have z : (s-r)^2 = 0 := by rw [sub_sq,show (2:k) = 0 from CharTwo.two_eq_zero,zero_mul,zero_mul,sub_zero,sq,
        CharTwo.add_self_eq_zero]
      exact pow_ne_zero 2 (sub_ne_zero.mpr ne) z
  have one := (ht 1).1
  simp only [ab.1,ab.2,zero_mul,zero_add] at hs one
  exact zero_ne_one (hs.symm.trans one)

end
end ACSP.Inversion.HamiltonCurve
