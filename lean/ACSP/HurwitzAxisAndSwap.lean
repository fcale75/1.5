import ACSP.HurwitzInterchange

/-! # The signed swap and the test on the remaining line -/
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
open scoped Matrix

variable [Fintype F] [CharP k 2] (D : Formulas F k) (odd : Odd (Fintype.card F))
    (two : (2:F) ≠ 0)

def swap : Swap D.Ω inclusion firstSign lastSign where
  a := mix (w F)
  σ := reverse
  conjugate := interchange
  exchange := rfl
  origin := by
    intro v
    change D.Ω (levi (outerGL (w F))) v 0 = _
    rw [Construction.levi_formula odd two, mulVec_zero]
  sign := first_at_zero D odd

def middle : L →* Triple := right.comp left

omit [Fintype F] in
theorem middle_axis : (inclusion (F := F)).comp middle = axis 1 := middle_eq

def axisTest : AxisTest D.Ω inclusion (mix (w F)) reverse L L where
  axis := middle
  fixed _ := rfl
  line := {x | x 0 = 0 ∧ x 2 = 0}
  detects := by
    rw [middle_axis]
    exact detects_line D two 1 _ (by intro t; simp)
  lam := mix
  member := ⟨w F,rfl⟩
  no := no_add two
  central := by
    intro s g
    have e : inclusion (middle g) = axis 1 g := DFunLike.congr_fun middle_axis g
    rw [e,commute_middle]
  pointwise := by
    intro s v x hx
    change D.Ω (levi (outerGL s)) v x = v x
    rw [Construction.levi_formula odd two]
    exact congrArg v (fixes_line s x hx.1 hx.2)

end
end ACSP.Hurwitz.FiniteModel.Blocks
