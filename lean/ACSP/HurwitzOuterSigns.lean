import ACSP.HurwitzPlaneProduct

/-! # The two signs on the outer pairs

In the integral basis used for reduction, the middle quaternionic
axis gives the middle symplectic pair. We use indices 0 and 2 for
the two factors in the hyperbolic plane.
-/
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

def firstSign : Triple := (w F * w F,1,1)
def lastSign : Triple := (1,1,w F * w F)

theorem first_inclusion :
    inclusion (firstSign (F := F)) = exchange F 0 * exchange F 0 := by
  change ((inclusion (F := F)).comp left) (w F * w F) = _
  rw [left_eq,map_mul,axis_w]

theorem last_inclusion :
    inclusion (lastSign (F := F)) = exchange F 2 * exchange F 2 := by
  change (((inclusion (F := F)).comp right).comp right) (w F * w F) = _
  rw [right_eq,map_mul,axis_w]

variable [Fintype F] [CharP k 2] (D : Formulas F k) (odd : Odd (Fintype.card F))
include odd

theorem sign_action (i : Fin 3) (v : Functions F k) (x : Space F) :
    D.Ω (exchange F i * exchange F i) v x = v (Function.update x i (-x i)) := by
  rw [map_mul,LinearEquiv.mul_apply,D.fourier,D.fourier]
  exact partial_square D.ψ D.add D.nt odd i v x

theorem first_at_zero (v : Functions F k) : D.Ω (inclusion firstSign) v 0 = v 0 := by
  rw [first_inclusion,sign_action D odd]
  simp

theorem outer_action (v : Functions F k) (x : Space F) (hx : x 1 = 0) :
    D.Ω (inclusion (firstSign * lastSign)) v x = v (-x) := by
  rw [map_mul,first_inclusion,last_inclusion,map_mul D.Ω,LinearEquiv.mul_apply,
    sign_action D odd,sign_action D odd]
  apply congrArg v
  funext i
  fin_cases i <;> simp [hx]

end
end ACSP.Hurwitz.FiniteModel.Blocks
