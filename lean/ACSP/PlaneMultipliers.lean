import ACSP.TurnClifford

/-! # Similitudes on a quaternionic plane in row coordinates -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {k : F}
local notation "ι" => algebraMap F D

def gram (k : F) : Mat D := diag (ι k) 1

def Mult (k t : F) (X : Mat D) : Prop :=
  X * gram k * Xᴴ = t • gram k

theorem Mult.mul {a b : F} {X Y : Mat D} (h : Mult k a X) (g : Mult k b Y) :
    Mult k (a*b) (X*Y) := by
  unfold Mult at *
  rw [conjTranspose_mul,mul_assoc X Y,← mul_assoc _ _ Xᴴ,mul_assoc X,g,
    mul_smul_comm,smul_mul_assoc,h,smul_smul,mul_comm b a]

include B in
theorem adjoint (s : F) (x : D) :
    block k s x * gram k = gram k * (block k s x)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block,gram,diag,Matrix.mul_apply,Fin.sum_univ_two,B.star_scalar,← map_mul,mul_comm s k]

theorem multiplier (v : F × D) : Mult k (Q B k v) (H k v) := by
  unfold Mult H
  rw [mul_assoc,← adjoint B,← mul_assoc,square B,smul_mul_assoc,one_mul]

omit [StarRing D] in
theorem unit_of_square {X : Mat D} {a : F} (na : a ≠ 0) (sq : X*X = a • (1 : Mat D)) :
    IsUnit X := by
  refine ⟨⟨X,a⁻¹ • X,?_,?_⟩,rfl⟩
  · rw [mul_smul_comm,sq,inv_smul_smul₀ na]
  rw [smul_mul_assoc,sq,inv_smul_smul₀ na]

theorem unit_block {v : F × D} (h : Q B k v ≠ 0) : IsUnit (H k v) :=
  unit_of_square h (square B k v.1 v.2)

include B in
theorem Mult.scale {a : F} {X : Mat D} (m : Mult k a X) (s : F) :
    Mult k (s^2*a) (s • X) := by
  have e : (s • X)ᴴ = s • Xᴴ := by
    ext i j
    rw [conjTranspose_apply,Matrix.smul_apply,Matrix.smul_apply,conjTranspose_apply,
      Algebra.smul_def,Algebra.smul_def,star_mul,B.star_scalar,Algebra.commutes]
  unfold Mult at *
  rw [e,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,m,smul_smul,smul_smul,sq,mul_assoc]

theorem ratio {v w : F × D} (h : Q B k v = Q B k w) (n : Q B k w ≠ 0) :
    Mult k 1 ((Q B k w)⁻¹ • (H k v * H k w)) ∧
    IsUnit ((Q B k w)⁻¹ • (H k v * H k w)) := by
  have e := Mult.scale B ((multiplier B (k := k) v).mul (multiplier B w)) (Q B k w)⁻¹
  rw [h,← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ n)] at e
  refine ⟨e,?_⟩
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero n)).map (algebraMap F (Mat D))).mul
    ((unit_block B (h.symm ▸ n : Q B k v ≠ 0)).mul (unit_block B n))


end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
