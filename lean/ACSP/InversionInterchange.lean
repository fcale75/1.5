import ACSP.InversionNorm

/-! # The canonical inversion on the fourth power in arbitrary fiber coordinates -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] (D : FirstBundle k X)

def interchangeScale (x : X) : kˣ := D.change x / D.change (-x)

theorem interchange_regular :
    D.functions.RegularChange (pullFrame D.M Neg.neg) D.M D.interchangeScale := by
  intro x
  have h := D.change_regular.inverse
  have f := D.regular_inversion x _ (h (-x))
  convert (D.functions.ring x).mul_mem (D.change_regular x) f using 1
  funext y
  simp only [Pi.mul_apply,pullFrame,neg_neg,interchangeScale,M,Pi.inv_apply,← Units.val_mul]
  congr 1
  simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

def liftNegative {c : X → kˣ}
    (h : D.functions.RegularChange (pullFrame D.M Neg.neg) D.M c) (y : D.Y) : D.Y :=
  h.linear ⟨fun x => y.val (-x),fun x => D.regular_inversion x _ (y.property (-x))⟩

theorem interchange_pair (u v : D.Half) :
    D.liftNegative D.interchange_regular (D.pair u v) = D.pair v u := by
  apply Subtype.ext
  funext x
  change (D.interchangeScale x).val * (D.pair u v).val (-x) = (D.pair v u).val x
  rw [pair_apply,pair_apply,neg_neg,interchangeScale,Units.val_div_eq_div_val]
  field_simp

theorem liftNegative_pair {c : X → kˣ}
    (h : D.functions.RegularChange (pullFrame D.M Neg.neg) D.M c) (u v : D.Half) :
    D.liftNegative h (D.pair u v) =
      (D.interchange_regular.inverse.compose h).linear (D.pair v u) := by
  rw [← D.interchange_pair u v]
  apply Subtype.ext
  funext x
  change (c x).val * (D.pair u v).val (-x) =
    (c x * (D.interchangeScale x)⁻¹).val *
      ((D.interchangeScale x).val * (D.pair u v).val (-x))
  rw [← mul_assoc,← Units.val_mul,inv_mul_cancel_right]

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
