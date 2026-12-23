import ACSP.HurwitzUniqueOperator

/-! # The quadratic multiplier is a normalized intertwiner -/

namespace ACSP.Hurwitz.FiniteModel.Construction
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F


local notation "W₃" => Vec (Fin 3) F

local notation "Ops" => Functions F k ≃ₗ[k] Functions F k
variable (ψ : F → kˣ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ a, ψ a ≠ 1)

def shearOp (B : M₃) : Ops where
  toFun f x := (ψ (quadratic B x) : k) * f x
  invFun f x := (↑(ψ (quadratic B x))⁻¹ : k) * f x
  left_inv f := by funext x; simp
  right_inv f := by funext x; simp
  map_add' f g := by funext x; simp [mul_add]
  map_smul' a f := by funext x; simp [mul_left_comm]

omit [Fintype F] in
theorem shear_value (B : M₃) (f : Functions F k) (x : Space F) :
    shearOp ψ B f x = (ψ (quadratic B x) : k) * f x := rfl

include add
omit [Fintype F] in
theorem shear_normal (B : M₃) : Normalized (shearOp ψ B) := by
  constructor
  · intro f
    funext x
    have e : quadratic B (-x) = quadratic B x := by
      simpa using quadratic_scale (-1) B x
    simp [reflect,shear_value,e]
  intro f _
  simp [shear_value,quadratic,psi_zero ψ add]

omit [Fintype F] in
theorem shear_cov (two : (2 : F) ≠ 0) (B : M₃) (h : B.IsSymm) :
    Covariant ψ (upper B h) (shearOp ψ B) := by
  intro w f
  obtain ⟨u,v,rfl⟩ := Sp.split w
  rw [upper_act]
  funext x
  rw [shear_value,shifted,shifted,shear_value,← mul_assoc,← mul_assoc,← Units.val_mul,
    ← Units.val_mul,← add,← add,phase_shear two B h]

end
end ACSP.Hurwitz.FiniteModel.Construction
