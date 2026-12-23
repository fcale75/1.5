import ACSP.DihedralIntegralMatrices

/-! # The two integral matrices, written as 1 + 2X -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)

def changeY (R : Type) [Ring R] (m : ℕ) : Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) R :=
  -Matrix.single (.inl 1) (.inl 1) 1

def shearXZ (R : Type) [Ring R] (m : ℕ) : Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) R :=
  Matrix.single (.inl 1) (.inl 2) 1 - Matrix.single (.inl 0) (.inl 1) 1 - Matrix.single (.inl 0) (.inl 2) 1

variable [CharZero Dᵐᵒᵖ]

theorem first_matrix : A.matrixRep P.s₀ = 1 + changeY D m + changeY D m := by
  ext i j
  change unop (A.f.symm (P.s₀.val (A.f ((v) j))) i) = _
  rw [A.reflection_coords,A.f.symm_apply_apply]
  simp [Pi.sub_apply,Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,changeY,
    Matrix.single_apply,apply_ite unop,mul_two,mul_ite,eq_comm]
  split_ifs <;> simp_all

theorem shear_matrix : A.matrixRep P.U = 1 + shearXZ D m + shearXZ D m := by
  ext i j
  change unop (A.f.symm (P.U.val (A.f ((v) j))) i) = _
  rw [A.unipotent_coords,A.f.symm_apply_apply]
  simp [Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,shearXZ,
    Matrix.single_apply,apply_ite unop,mul_two,mul_ite,eq_comm]
  by_cases h : i = Sum.inl 1 <;> by_cases t : i = Sum.inl 0 <;>
    simp [h,t] <;> abel

end
end ACSP.Hermitian.Form.UnitPair.Frame
