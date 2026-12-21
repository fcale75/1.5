import ACSP.FirstBundleFree
import ACSP.InversionInterchange

/-! # A change of frame over negation is regular if it takes sections to sections -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] (D : FirstBundle k X)

theorem regular_of_sections (c : X → kˣ)
    (h : ∀ y : D.Y, ∃ z : D.Y, ∀ x, z.val x = (c x).val * y.val (-x)) :
    D.functions.RegularChange (pullFrame D.M Neg.neg) D.M c := by
  intro x
  obtain ⟨y,hy⟩ := D.nonzero_at (-x)
  obtain ⟨z,hz⟩ := h y
  have a := D.regular_inversion x _ (y.property (-x))
  apply D.functions.cancel x _ _ a (mul_ne_zero (D.M (-x) (-x)).ne_zero hy)
  convert z.property x using 1
  funext t
  change ((D.M (-x) (-t)).val * y.val (-t)) *
    (D.M x t * c t / D.M (-x) (-t)).val = (D.M x t).val * z.val t
  rw [hz,Units.val_div_eq_div_val,Units.val_mul]
  field_simp

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
