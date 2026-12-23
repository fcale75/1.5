import ACSP.DihedralIsogenyIndex

/-! # A test modulo p for membership in the common level -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D]

open Form.UnitPair.Frame NumberField IsDedekindDomain
variable {r : ℕ}
namespace AuxiliaryOrder
variable (A : AuxiliaryOrder D r)
open Matrix
open scoped Matrix.Module
variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (F : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S

variable [CharZero D]

omit [CharZero D] in
theorem half_multiple {M : Type} [AddCommGroup M] {x y : M}
    (h : x+x = A.p • y) : ∃ z, x = A.p • z := by
  let n := 2*A.n
  have e : A.p = 1 + n*2 := by unfold n; rw [A.eq]; omega
  refine ⟨x - n • y,?_⟩
  rw [smul_sub,smul_comm A.p n,← h]
  conv_rhs => lhs; rw [e,add_smul,one_smul,mul_smul,two_smul]
  rw [add_sub_cancel_right]

theorem common_mod_prime (g : F.levelTwo (ι)) :
    g ∈ A.common F ↔ ∃ Y : Matrix (J) (J) A.S,
      Matrix.scalar _ A.b * F.integralRep (ι) g * Matrix.scalar _ (star A.b) = A.p • Y := by
  constructor
  · intro hg
    exact ⟨_,(A.other_matrix F ⟨g,hg⟩).symm⟩
  rintro ⟨Y,hy⟩
  obtain ⟨X,hx⟩ := F.integral_level (ι) g
  change F.integralRep (ι) g = _ at hx
  rw [A.common_iff F g X hx]
  let B := Matrix.scalar (J) A.b
  let C := Matrix.scalar (J) (star A.b)
  have h : B * X * C + B * X * C = A.p • (Y-1) := by
    rw [smul_sub,← hy,hx,mul_add,mul_add,mul_one,add_mul,add_mul,A.adjoint_product.2]
    unfold B C
    abel
  obtain ⟨Z,hz⟩ := A.half_multiple h
  refine ⟨Z,?_⟩
  have e : B * X * C = Z * B * C := by
    rw [hz,Matrix.mul_assoc Z]
    unfold B C
    rw [A.adjoint_product.2,Matrix.mul_smul,Matrix.mul_one]
  apply Matrix.ext
  intro i j
  have entry := congrArg (fun M : Matrix (J) (J) A.S => (ι).inc (M i j)) e
  simp only [C,Matrix.scalar_apply,Matrix.mul_diagonal,map_mul,(ι).conj] at entry
  apply (ι).inj
  exact mul_right_cancel₀ (show star ((ι).inc A.b) ≠ 0 by simpa using A.nonzero) entry

end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
