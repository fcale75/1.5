import ACSP.TraceFreeIdeal

/-! # From the special unitary Lie algebra to traceless matrices -/
namespace ACSP.Picard.Sim.Infinitesimal
open Matrix Shear
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [CharZero K]
local notation "M" => Matrix (Fin 3) (Fin 3) K
variable [StarRing K] (H : GL (Fin 3) K) (h : H.valᴴ = H.val)
    (w : K) (hw : star w = -w) (nz : w ≠ 0)

def adj (X : M) : M := (H⁻¹).val * Xᴴ * H.val

def special (X : M) : Prop := X.trace = 0 ∧ adj H X = -X

omit [CharZero K] in
theorem special_iff (X : M) :
    special H X ↔ X.trace = 0 ∧ Xᴴ * H.val + H.val * X = 0 := by
  unfold special adj
  rw [mul_assoc,Units.inv_mul_eq_iff_eq_mul,add_eq_zero_iff_eq_neg,mul_neg]

omit [CharZero K] in
theorem adj_trace (X : M) : (adj H X).trace = star X.trace := by
  rw [adj,trace_mul_comm,← mul_assoc,Units.mul_inv,one_mul,trace_conjTranspose]

omit [CharZero K] in
theorem adj_smul (r : K) (X : M) : adj H (r • X) = star r • adj H X := by
  rw [adj,conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,adj]

omit [CharZero K] in
theorem adj_add (X Y : M) : adj H (X + Y) = adj H X + adj H Y := by
  simp only [adj,conjTranspose_add,mul_add,add_mul]

omit [CharZero K] in
theorem adj_sub (X Y : M) : adj H (X - Y) = adj H X - adj H Y := by
  simp only [adj,conjTranspose_sub,mul_sub,sub_mul]

omit [CharZero K] in
include h in
theorem adj_adj (X : M) : adj H (adj H X) = X := by
  have inv : (H⁻¹).valᴴ = (H⁻¹).val := by
    have e := congrArg Matrix.conjTranspose H.inv_val
    rw [conjTranspose_mul,h,conjTranspose_one] at e
    change H.val * (H⁻¹).valᴴ = 1 at e
    rw [← one_mul ((H⁻¹).valᴴ),← H.inv_val,mul_assoc,e,mul_one]
    rfl
  rw [adj,adj,conjTranspose_mul,conjTranspose_mul,inv,h,conjTranspose_conjTranspose,
    ← mul_assoc,Units.inv_mul,one_mul,mul_assoc,Units.inv_mul,mul_one]

include h hw nz in
theorem split_special (X : M) (tr : X.trace = 0) :
    ∃ Y Z, special H Y ∧ special H Z ∧ X = Y + w • Z := by
  let r := (2:K)⁻¹
  have sr : star r = r := by simp [r]
  refine ⟨r • (X - adj H X),w⁻¹ • r • (X + adj H X),⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rw [trace_smul,trace_sub,adj_trace,tr,star_zero,sub_zero,smul_zero]
  · rw [adj_smul,sr,adj_sub,adj_adj H h,← neg_sub X,smul_neg]
  · rw [trace_smul,trace_smul,trace_add,adj_trace,tr,star_zero,add_zero,smul_zero,smul_zero]
  · rw [adj_smul,star_inv₀,hw,inv_neg,neg_smul,adj_smul,sr,adj_add,adj_adj H h,add_comm]
  rw [smul_inv_smul₀ nz,← smul_add,sub_add_add_cancel,← two_smul K]
  exact (inv_smul_smul₀ two_ne_zero X).symm

end
end ACSP.Picard.Sim.Infinitesimal
