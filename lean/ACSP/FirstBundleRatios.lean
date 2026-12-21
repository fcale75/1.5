import ACSP.FirstBundleFree

/-! # Sections of a bundle generated at every point, recognized by ratios -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
noncomputable section
variable {k P : Type} [Field k] [AddCommGroup P] (D : FirstBundle k P)

theorem section_of_ratios (s : P → k)
    (h : ∀ x (t : D.Y), t.val x ≠ 0 → (fun y => s y / t.val y) ∈ D.functions.ring x) :
    s ∈ D.Y := by
  intro x
  obtain ⟨t,ht⟩ := D.nonzero_at x
  have b := t.property x
  apply D.functions.cancel x _ _ b (mul_ne_zero (D.M x x).ne_zero ht)
  convert (D.functions.ring x).mul_mem (h x t ht) ((D.functions.ring x).mul_mem b b) using 1
  funext y
  simp only [Pi.mul_apply]
  by_cases hz : t.val y = 0
  · simp [hz]
  field_simp

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
