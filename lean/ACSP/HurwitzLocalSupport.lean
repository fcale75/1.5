import ACSP.HurwitzSquareSupport

/-! # Congruence invariance bounds the support in all three variables -/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p
variable {c : ℚ_[p]ˣ} (R : Scale c)
variable {k : Type} [Field k] [CharP k 2] {ψ : ℚ_[p] → kˣ}
    (A : Base (PadicInt.subring p) ψ)
local notation "W" => Test k (Fin 3) ℚ_[p]
local notation "X" => Fin 3 → ℚ_[p]

def Bound (f : W) : Prop := ∀ x, f.val x ≠ 0 → ∀ i, x i / R.s.val ∈ O

def FixedShears (c : ℚ_[p]ˣ) (f : W) : Prop :=
  ∀ (i : Fin 3) (b : P), b ∈ O →
    A.Ω c (upper (single i i ((p:P) * b)) (transpose_single _ _ _)) f = f

theorem support {f : W} (h : FixedShears A c f) : Bound R f := by
  intro x hx i
  apply scale_bound
  apply A.detect
  intro b hb
  have e := congrArg (fun y : W => y.val x) (h i b hb)
  change (A.action (0:Fin 3) c (upper _ _) f).val x = f.val x at e
  have eq := (A.shear (0:Fin 3) c _ (transpose_single i i ((p:P)*b)) f x).symm.trans e
  rw [single_mulVec] at eq
  change (ψ (c.val * (x ⬝ᵥ Pi.single i ((p:P)*b*x i))) : k) * f.val x = _ at eq
  rw [dotProduct_single] at eq
  apply Units.ext
  rw [Units.val_one]
  apply mul_right_cancel₀ hx
  rw [one_mul,show c.val * p * (x i)^2 * b = c.val * (x i * (p * b * x i)) by ring]
  exact eq

end
end ACSP.Hurwitz.LocalModel
