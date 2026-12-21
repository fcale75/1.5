import ACSP.TorusCocycle

/-! # Conjugation on a symplectic plane -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

open ReflectionRoot
local notation "A" => ReflectionRoot.first (P := K) i
local notation "B" => (1 - (A))

omit [CharZero K] in
theorem plane_commutes (b a : Kˣ) (D : GL I K)
    (e : D.val = a.val • (1 : Matrix I I K)) :
    Commute (h i b) (levi D) := by
  apply Subtype.ext
  have inv : D.inv = a.inv • (1 : Matrix I I K) := by
    have t : D.val * (a.inv • (1 : Matrix I I K)) = 1 := by
      rw [e,Matrix.smul_mul,Matrix.one_mul,smul_smul,a.val_inv,one_smul]
    have f := congrArg (fun M => D.inv * M) t
    rwa [← Matrix.mul_assoc,D.inv_val,Matrix.one_mul,Matrix.mul_one,eq_comm] at f
  change (h i b).val * fromBlocks D.val 0 0 D.invᵀ =
    fromBlocks D.val 0 0 D.invᵀ * (h i b).val
  rw [h_matrix,e,inv,transpose_smul,transpose_one,fromBlocks_multiply,fromBlocks_multiply]
  simp

omit [CharZero K] in
theorem h_x (a : Kˣ) (t : K) :
    h i a * x i t * (h i a)⁻¹ = x i (a.val^2*t) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  change (h i a).val * fromBlocks 1 (t • A) 0 1 =
    fromBlocks 1 ((a.val^2*t) • A) 0 1 * (h i a).val
  rw [h_matrix,fromBlocks_multiply,fromBlocks_multiply]
  have e : (a.val^2*t)*a.inv = a.val*t := by
    rw [mul_right_comm,pow_two,mul_assoc a.val a.val,a.val_inv,mul_one]
  simp at e
  simp [Matrix.add_mul,Matrix.mul_add,ReflectionRoot.reverse,ReflectionRoot.orthogonal,
    idempotent,smul_smul,e,mul_comm t]

omit [CharZero K] in
theorem w_one_x (t : K) :
    w i 1 * x i t * (w i 1)⁻¹ = y i (-t) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  change (w i (1:Kˣ)).val * fromBlocks 1 (t • A) 0 1 =
    fromBlocks 1 0 ((-t) • A) 1 * (w i (1:Kˣ)).val
  rw [w_matrix,fromBlocks_multiply,fromBlocks_multiply]
  simp [ReflectionRoot.reverse,ReflectionRoot.orthogonal,idempotent]

omit [CharZero K] in
theorem w_one_h (a : Kˣ) :
    w i 1 * h i a * (w i 1)⁻¹ = h i a⁻¹ := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  change (w i (1:Kˣ)).val * (h i a).val = (h i a⁻¹).val * (w i (1:Kˣ)).val
  rw [w_matrix,h_matrix,h_matrix,fromBlocks_multiply,fromBlocks_multiply]
  simp [Matrix.add_mul,Matrix.mul_add,ReflectionRoot.reverse,ReflectionRoot.orthogonal,
    ReflectionRoot.complement,idempotent]

omit [CharZero K] in
theorem swap_h (a : Kˣ) :
    swap I 1 * h i a * (swap I 1)⁻¹ = h i a⁻¹ := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  change (swap I (1:K)).val * (h i a).val = (h i a⁻¹).val * (swap I (1:K)).val
  rw [swap_matrix one_ne_zero,h_matrix,h_matrix,fromBlocks_multiply,fromBlocks_multiply]
  simp

end RankOne

end
end ACSP.Sp

