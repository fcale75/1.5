import ACSP.DihedralTraceTensor

/-! # The trace of a right Hermitian pairing -/
namespace ACSP.Hermitian.Trace
open NumberField Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D E : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    (R : QuaternionModel ℚ D) (B : QuaternionModel F E)
local notation "T" => Algebra.trace ℚ F
local notation "ι" => algebraMap ℚ F
local notation "d₀" => algebraMap ℚ D
local notation "e₀" => algebraMap F E
open MulOpposite
open scoped TensorProduct

theorem opposite_transfer (x : E) :
    transfer R.opposite B.opposite (op x) = op (transfer R B x) := by
  apply R.opposite.equiv.injective
  rw [transfer_coordinates]
  change _ = R.equiv (star (transfer R B x))
  rw [← transfer_conjugate,transfer_coordinates]
  rfl

variable {R B} (M : BaseChange R B)
variable {V : Type} [AddCommGroup V] [Module Eᵐᵒᵖ V] (H : RightForm E V)
local notation "M₀" => opposite_base M

theorem right_transfer (x y : V) :
    letI : Module Dᵐᵒᵖ V := overRationals (V := V) (M₀)
    (rationalForm (M₀) H.left).h x y = op (transfer R B (H.h y x)) :=
  opposite_transfer R B (H.h y x)

theorem right_scalar (x : D) (y : V) :
    letI : Module Dᵐᵒᵖ V := overRationals (V := V) (M₀)
    op x • y = op (embed M x) • y := by
  change embed (M₀) (op x) • y = _
  rw [opposite_embed]

end
end ACSP.Hermitian.Trace
