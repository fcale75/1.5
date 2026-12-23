import ACSP.DihedralRigidPullback

/-! # The left representation obtained by inverse pullback -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix Inversion Arithmetic.Dihedral
noncomputable section
variable {D O C I k : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D} [Field k]
    {B : PicardAction ι I C}
local notation "Mat" => Matrix I I O

namespace PullbackSpaces
variable (P : PullbackSpaces B k) {G : Type} [Group G] (r : G →* Matrix I I O)
    {L N : C} (fix : ∀ g, B.pull (r g) L = L)

def representation (fix : ∀ g, B.pull (r g) L = L) : G →* P.space L ≃ₗ[k] P.space L where
  toFun g := {
    toLinearMap := P.inversePull r fix g
    invFun := P.inversePull r fix g⁻¹
    left_inv x := by
      change P.inversePull r fix g⁻¹ (P.inversePull r fix g x) = x
      rw [← P.inversePull_mul,inv_mul_cancel,P.inversePull_one]
    right_inv x := by
      change P.inversePull r fix g (P.inversePull r fix g⁻¹ x) = x
      rw [← P.inversePull_mul,mul_inv_cancel,P.inversePull_one] }
  map_one' := LinearEquiv.ext (P.inversePull_one r fix)
  map_mul' g h := LinearEquiv.ext (P.inversePull_mul r fix g h)

theorem apply_representation (g : G) (x : P.space L) :
    P.representation r fix g x = P.pull (r g⁻¹) (fix g⁻¹) x := rfl

theorem intertwine (stable : ∀ g, B.pull (r g) N = N)
    (f : Mat) (hf : B.pull f L = N) (g h : G) (sq : r h * f = f * r g) (x : P.space L) :
    P.representation r stable g (P.pull f hf x) =
      P.pull f hf (P.representation r fix h x) := by
  have eq : f * r g⁻¹ = r h⁻¹ * f := by
    calc
      _ = (r h⁻¹ * r h) * (f * r g⁻¹) := by rw [← map_mul,inv_mul_cancel,map_one,one_mul]
      _ = _ := by
        rw [Matrix.mul_assoc,← Matrix.mul_assoc (r h),sq,Matrix.mul_assoc f,
          ← map_mul,mul_inv_cancel,map_one,mul_one]
  exact P.square _ _ _ _ (stable g⁻¹) hf hf (fix h⁻¹) eq x

end PullbackSpaces
end
end ACSP.Hermitian.Form.UnitPair.Frame
