import ACSP.DihedralFrameMatrix

/-! # The Rosati identity in the frame -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)

def theta (R : Type) [Ring R] (m : ℕ) : Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) R :=
  Matrix.of fun i j => if swap m i = j then 1 else 0

variable {R : Type} [Ring R]

theorem theta_mul (X : Matrix (J) (J) R) (i j : J) :
    (theta R m * X) i j = X (swap m i) j := by
  simp [Matrix.mul_apply,theta,ite_mul]

theorem theta_square (R : Type) [Ring R] (m : ℕ) :
    theta R m * theta R m = 1 := by
  ext i j
  rw [theta_mul]
  simp [theta,swap,Matrix.one_apply]

theorem rosati (g : H.group) :
    (A.matrixRep g)ᴴ * theta D m * A.matrixRep g = theta D m := by
  ext i j
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [theta_mul,conjTranspose_apply]
  let x := A.f.symm (g.val (A.f ((v) j)))
  let y := A.f.symm (g.val (A.f ((v) i)))
  have e := A.gram x y
  have z : H.h (A.f x) (A.f y) = H.h (A.f ((v) j)) (A.f ((v) i)) := by
    unfold x y
    rw [A.f.apply_symm_apply,A.f.apply_symm_apply]
    exact g.property _ _
  rw [z,A.read] at e
  have t := congrArg unop e.symm
  simp only [Finset.unop_sum,unop_mul,unop_star,Pi.basisFun_apply,Pi.single_apply,
    apply_ite unop,unop_one,unop_zero] at t
  exact t

theorem inverse_matrix (g : H.group) :
    A.matrixRep g⁻¹ = theta D m * (A.matrixRep g)ᴴ * theta D m := by
  have e := congrArg (fun X => theta D m * X * A.matrixRep g⁻¹) (A.rosati g)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (A.matrixRep g),
    ← map_mul,mul_inv_cancel,map_one,Matrix.mul_one,theta_square,Matrix.one_mul] at e
  exact e.symm

end
end ACSP.Hermitian.Form.UnitPair.Frame
