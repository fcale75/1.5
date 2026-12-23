import ACSP.HurwitzRowIsometries

/-! # Faithful action on the diagonal Hamilton plane -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Matrix Hermitian Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
local notation "H₀" => hamilton.hermitian signature
local notation "V₀" => Fin 3 → Q
local notation "G₀" => Form.group (hamilton.hermitian signature)

def rowMatrix (g : G₀) : M := LinearMap.toMatrixRight' g.val.toLinearMap

theorem rowMatrix_act (g : G₀) (x : V₀) : x ᵥ* rowMatrix g = g.val x :=
  LinearMap.congr_fun (LinearMap.toMatrixRight'.symm_apply_apply g.val.toLinearMap) x

theorem rowMatrix_injective : Function.Injective rowMatrix := by
  intro g h eq
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  rw [← rowMatrix_act,← rowMatrix_act,eq]

theorem rowMatrix_one : rowMatrix 1 = 1 := by
  apply vecMul_injective
  funext x
  exact (rowMatrix_act 1 x).trans (vecMul_one x).symm

theorem rowMatrix_mul (g h : G₀) : rowMatrix (g*h) = rowMatrix h * rowMatrix g := by
  apply vecMul_injective
  funext x
  change x ᵥ* rowMatrix (g*h) = x ᵥ* (rowMatrix h * rowMatrix g)
  rw [← vecMul_vecMul,rowMatrix_act,rowMatrix_act,rowMatrix_act]
  rfl

theorem rowMatrix_isometry (g : G₀) : rowMatrix g * diagonalJ * (rowMatrix g)ᴴ = diagonalJ := by
  apply (row_criterion _).mp
  intro x y
  rw [rowMatrix_act,rowMatrix_act]
  exact g.property x y

def actRows (g : Linear) : (V₀) ≃ₗ[Q] (V₀) where
  toFun x := x ᵥ* asRows (mat g)
  invFun x := x ᵥ* asRows (mat g⁻¹)
  map_add' := add_vecMul _
  map_smul' a x := smul_vecMul a x _
  left_inv x := by
    dsimp only
    rw [vecMul_vecMul,← asRows_mul,← mat_mul,inv_mul_cancel,mat_one,asRows_one,vecMul_one]
  right_inv x := by
    dsimp only
    rw [vecMul_vecMul,← asRows_mul,← mat_mul,mul_inv_cancel,mat_one,asRows_one,vecMul_one]

def toPlane : Linear →* G₀ where
  toFun g := ⟨actRows g,(row_action_iff _).mpr (isometry g)⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change x ᵥ* asRows (mat 1) = x
    rw [mat_one,asRows_one,vecMul_one]
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change x ᵥ* asRows (mat (g*h)) = (x ᵥ* asRows (mat h)) ᵥ* asRows (mat g)
    rw [mat_mul,asRows_mul,vecMul_vecMul]

theorem toPlane_rows (g : Linear) : rowMatrix (toPlane g) = asRows (mat g) := by
  apply vecMul_injective
  funext x
  exact rowMatrix_act (toPlane g) x

theorem toPlane_injective : Function.Injective toPlane := by
  intro g h e
  have eq := congrArg rowMatrix e
  rw [toPlane_rows,toPlane_rows] at eq
  exact mat_inj ((Function.LeftInverse.injective asColumns_asRows) eq)

end
end ACSP.Hurwitz.Arithmetic
