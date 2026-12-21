import ACSP.FrameTranslations

/-! # Pullback by multiplication and the first-factor action on sections -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] {R : LocalFunctions k X}
    {F G H : Frame k X}

def multiple (F : Frame k X) (j : ℕ) : Frame k X :=
  fun x y => F (j • x) (j • y)

def multiplyPull (R : LocalFunctions k X) (F : Frame k X) (j : ℕ)
    (reg : ∀ x f, f ∈ R.ring (j • x) → (fun y => f (j • y)) ∈ R.ring x) :
    R.sections F →ₗ[k] R.sections (multiple F j) where
  toFun s := ⟨fun x => s.val (j • x),fun x => reg x _ (s.property _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def translateBy {x : X} {c : X → kˣ} (h : R.RegularChange (move F x) F c) :
    R.sections F ≃ₗ[k] R.sections F :=
  (translateLinear R F x).trans h.equiv

theorem translate_value {x : X} {c : X → kˣ} (h : R.RegularChange (move F x) F c)
    (s : R.sections F) : R.value F 0 (translateBy h s) = 0 ↔ R.value F x s = 0 := by
  change (c 0).val * s.val (0+x) = 0 ↔ s.val x = 0
  rw [zero_add,mul_eq_zero,or_iff_right (c 0).ne_zero]

theorem Same.moved (h : R.Same F G) (a : X) :
    R.Same (move F a) (move G a) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨fun x => c (x+a),fun x => R.translate x a _ (hc (x+a))⟩

theorem Same.reverse (h : R.Same F G) : R.Same G F := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c⁻¹,RegularChange.inverse hc⟩

namespace Root
variable {P B : Type} [AddCommGroup P] [AddCommGroup B] {φ : X →+ B}
    (D : Root k P φ)

theorem torsion_lift {j : ℕ} (symm : D.functions.Same (multiple D.M j) (D.M^(j^2)))
    {x : X} (hx : j^2 • x = 0) :
    ∃ c, D.functions.RegularChange (move (multiple D.M j) x) (multiple D.M j) c :=
  ((symm.moved x).chain (D.invariant_fourth hx)).chain symm.reverse

end Root
end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
