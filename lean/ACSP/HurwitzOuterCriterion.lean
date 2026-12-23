import ACSP.HurwitzOuterSigns

/-! # Only one plane factor needs to lift for the detection argument -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F
local notation "Triple" => L × L × L
open ProductCohomology Inflation

variable [Fintype F] [CharP k 2] (D : Formulas F k)
    (two : (2:F) ≠ 0) (odd : Odd (Fintype.card F))
    {P : Type} [Group P] (q : P →* (SpecialLinearGroup (Fin 2) F ×
      SpecialLinearGroup (Fin 2) F × SpecialLinearGroup (Fin 2) F))
    (z : P) (image : q z = firstSign * lastSign) (central : ∀ g, z*g = g*z)
    (lift : ∀ a, ∃ u, q u = (a,1,1))

def outer : OuterPlane D.Ω inclusion firstSign lastSign P where
  q := q
  z := z
  image := image
  central := central
  plane := {x | x 1 = 0}
  detects := by
    intro f h
    apply detects_line D two 0 {x | x 1 = 0} (by intro t; simp) f
    intro a x hx
    obtain ⟨u,e⟩ := lift a
    have eq : inclusion (q u) = axis 0 a := by
      rw [e]
      exact DFunLike.congr_fun (left_eq (F := F)) a
    have he := h u x hx
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,eq] at he
    exact he
  negates := by
    intro v x hx
    rw [image]
    exact outer_action D odd v x hx

end
end ACSP.Hurwitz.FiniteModel.Blocks
