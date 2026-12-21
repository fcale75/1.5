import ACSP.CurveDoubling

/-! # The degree-five coefficient in the equation of the elliptic curve -/
namespace ACSP.Inversion.HamiltonCurve
open Polynomial WeierstrassCurve
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 2000000

theorem fifth_coefficient (a b c d e f g : k)
    (h : let x : k[X] := C a * X^2 + C b * X + C c
         let y : k[X] := C d * X^3 + C e * X^2 + C f * X + C g
         y^2 + y = x^3) : a = 0 ∨ b = 0 := by
  have eq := congrArg (fun p : k[X] => p.coeff 5) h
  rw [pow_succ (C a * X^2 + C b * X + C c : k[X]) 2] at eq
  simp only [add_sq,CharTwo.two_eq_zero,zero_mul,add_zero,mul_pow,← pow_mul,
    ← map_pow] at eq
  simp [coeff_mul,Finset.Nat.antidiagonal_succ,coeff_X,-map_pow] at eq
  exact eq

end
end ACSP.Inversion.HamiltonCurve
