import ACSP.DihedralMatrixIndex

/-! # A finite-index comparison on the level subgroup -/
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

theorem common_finite : (A.common F).FiniteIndex := by
  have : Module.Finite ℤ A.S := Module.Finite.of_fg A.maximal.1.1
  apply finite_index_level (F.integralRep (ι)) (A.common F)
    (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) A.prime.ne_zero)
  intro g X h
  apply A.deep_mem F g X
  rwa [mul_smul,two_smul,← add_assoc] at h

theorem other_matrix (g : A.common F) :
    A.p • F.integralRep (ι) (A.other F g) =
      Matrix.scalar _ A.b * F.integralRep (ι) g.val * Matrix.scalar _ (star A.b) := by
  rw [← A.commute_matrix F g,Matrix.mul_assoc,A.adjoint_product.2,Matrix.mul_smul,
    Matrix.mul_one]

theorem common_iff (g : F.levelTwo (ι)) (X : Matrix (J) (J) A.S)
    (level : F.integralRep (ι) g = 1 + X + X) :
    g ∈ A.common F ↔
      ∃ Y : Matrix (J) (J) A.S, Matrix.scalar _ A.b * X = Y * Matrix.scalar _ A.b := by
  let B := Matrix.scalar (J) A.b
  constructor
  · intro hg
    let h := (A.other F ⟨g,hg⟩)
    obtain ⟨Y,hy⟩ := F.integral_level (ι) h
    change F.integralRep (ι) h = _ at hy
    have e : F.integralRep (ι) h * B = B * F.integralRep (ι) g :=
      A.commute_matrix F ⟨g,hg⟩
    rw [hy,level,mul_add,mul_add,mul_one,add_mul,add_mul,one_mul,
      add_assoc,add_assoc] at e
    have t := add_left_cancel e
    refine ⟨Y,?_⟩
    apply Matrix.ext
    intro i j
    apply (ι).inj
    have q := congrArg (fun M : Matrix (J) (J) A.S => (ι).inc (M i j)) t
    simp only [Matrix.add_apply,← two_mul] at q
    exact mul_left_cancel₀ two_ne_zero q.symm
  rintro ⟨Y,h⟩
  have e : (1 + Y + Y) * B = B * F.integralRep (ι) g := by
    rw [level,mul_add,mul_add,mul_one,add_mul,add_mul,one_mul]
    unfold B
    rw [h]
  have t := congrArg (ι).inc.mapMatrix e
  unfold B at t
  rw [map_mul,map_mul,map_scalar,rep_map,← F.conjugate_matrix A.nonzero A.multiplier] at t
  refine ⟨Y,?_⟩
  ext i j
  have entry := congrArg (fun M : Matrix (J) (J) D => M i j) t
  simp only [map_add,map_one,Matrix.scalar_apply,Matrix.mul_diagonal] at entry
  exact mul_right_cancel₀ A.nonzero entry.symm

end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
