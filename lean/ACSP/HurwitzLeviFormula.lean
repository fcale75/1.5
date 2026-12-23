import ACSP.HurwitzConstructWeil

/-! # The Levi formula has no residual scalar -/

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
variable [CharP k 2] (odd : Odd (Fintype.card F)) (two : (2 : F) ≠ 0)

open scoped Matrix
variable (A : GL (Fin 3) F)

def leviOp : Ops where
  toFun f x := f (A.valᵀ *ᵥ x)
  invFun f x := f (A.invᵀ *ᵥ x)
  left_inv f := by
    funext x
    dsimp only
    rw [mulVec_mulVec,← transpose_mul,A.inv_val,transpose_one,one_mulVec]
  right_inv f := by
    funext x
    dsimp only
    rw [mulVec_mulVec,← transpose_mul,A.val_inv,transpose_one,one_mulVec]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype F] [CharP k 2] in
theorem levi_value (f : Functions F k) (x : Space F) :
    leviOp A f x = f (A.valᵀ *ᵥ x) := rfl

omit [Fintype F] [CharP k 2] in
theorem levi_normal : Normalized (leviOp (k := k) A) := by
  refine ⟨?_,?_⟩
  · intro f
    funext x
    simp [reflect,levi_value,mulVec_neg]
  intro f _
  simp [levi_value]

omit [Fintype F] [CharP k 2] in
theorem levi_cov : Covariant ψ (levi A) (leviOp A) := by
  intro w f
  obtain ⟨u,v,rfl⟩ := Sp.split w
  have pair : act (levi A) (Sum.elim u v) = Sum.elim (A.val *ᵥ u) (A.invᵀ *ᵥ v) := by
    simp [act,levi,fromBlocks_mulVec]
  have dot (y : Space F) : (A.val *ᵥ u) ⬝ᵥ y = u ⬝ᵥ A.valᵀ *ᵥ y := by
    rw [dotProduct_mulVec,vecMul_transpose]
  rw [pair]
  funext x
  rw [levi_value,shifted,shifted,levi_value,mulVec_sub,phaseAt,phaseAt,dot,dot,
    mulVec_mulVec,← transpose_mul,A.inv_val,transpose_one,one_mulVec]

include odd two in
theorem levi_formula (D : Formulas F k) (f : Functions F k) (x : Space F) :
    D.Ω (levi A) f x = f (A.valᵀ *ᵥ x) := by
  rw [unique_action odd two,action_eq D.ψ D.add D.nt odd two _ _
    (levi_cov D.ψ A) (levi_normal A),levi_value]

end
end ACSP.Hurwitz.FiniteModel.Construction
