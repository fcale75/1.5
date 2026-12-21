import ACSP.SpecialUnitarySimple

/-! # The Lie algebra of the projective unitary group

Subtract one third of the trace. This kills precisely the center
and identifies the quotient with the special unitary Lie algebra.
-/
namespace ACSP.Picard.Sim.Infinitesimal
open Matrix Shear
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [CharZero K]
local notation "M" => Matrix (Fin 3) (Fin 3) K
variable [StarRing K] (H : GL (Fin 3) K) (h : H.valᴴ = H.val)
    (w : K) (hw : star w = -w) (nz : w ≠ 0)

/-- The infinitesimal similitude equation with rational multiplier. -/
def similitude (X : M) : Prop :=
  ∃ c : ℚ, Xᴴ * H.val + H.val * X = (c:K) • H.val

def project : (M) →ₗ[K] (M) where
  toFun X := X - (X.trace / 3) • (1 : M)
  map_add' X Y := by rw [trace_add,add_div,add_smul]; abel
  map_smul' r X := by
    rw [trace_smul,smul_eq_mul,mul_div_assoc,RingHom.id_apply,smul_sub,smul_smul]

omit [StarRing K] in
theorem project_trace (X : M) : (project X).trace = 0 := by
  change (X - (X.trace / 3) • (1:M)).trace = 0
  rw [trace_sub,trace_smul,trace_one,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul,
    div_mul_cancel₀ _ (by norm_num : (3:K) ≠ 0),sub_self]

omit [CharZero K] [StarRing K] in
theorem project_fixed (X : M) (tr : X.trace = 0) : project X = X := by
  change X - (X.trace / 3) • (1:M) = X
  rw [tr,zero_div,zero_smul,sub_zero]

omit [StarRing K] in
theorem project_scalar (c : K) : project (c • (1:M)) = 0 := by
  change c • (1:M) - ((c • (1:M)).trace / 3) • (1:M) = 0
  rw [trace_smul,trace_one,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul,
    mul_div_cancel_right₀ _ (by norm_num : (3:K) ≠ 0),sub_self]

omit [CharZero K] [StarRing K] in
theorem project_bracket (X Y : M) :
    project (X * Y - Y * X) = project X * project Y - project Y * project X := by
  rw [project_fixed _ (by rw [trace_sub,trace_mul_comm,sub_self])]
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,sub_mul,mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,smul_smul]
  rw [mul_comm (X.trace / 3)]
  abel

omit [CharZero K] in
theorem project_adjoint (X : M) : project (adj H X) = adj H (project X) := by
  have one : adj H 1 = 1 := by rw [adj,conjTranspose_one,mul_one,Units.inv_mul]
  change adj H X - ((adj H X).trace / 3) • (1:M) =
    adj H (X - (X.trace / 3) • (1:M))
  rw [adj_sub,adj_smul,one,adj_trace,star_div₀]
  simp

theorem project_special {X : M} (x : similitude H X) : special H (project X) := by
  obtain ⟨c,hc⟩ := x
  have h : adj H X + X = (c:K) • (1:M) := by
    have e := congrArg (fun A : M => (H⁻¹).val * A) hc
    simp only [mul_add,← mul_assoc,Units.inv_mul,one_mul,Matrix.mul_smul] at e
    exact e
  have e := congrArg project h
  rw [map_add,project_adjoint,project_scalar] at e
  exact ⟨project_trace _,eq_neg_of_add_eq_zero_left e⟩

omit [CharZero K] in
theorem special_similitude {X : M} (x : special H X) : similitude H X := by
  exact ⟨0,by rw [Rat.cast_zero,zero_smul]; exact ((special_iff H _).mp x).2⟩

include h hw nz in
theorem project_center (X : M) :
    project X = 0 ↔ ∀ Y, similitude H Y → Y * X = X * Y := by
  constructor
  · intro eq Y _
    have s : X = (X.trace / 3) • (1:M) := sub_eq_zero.mp eq
    conv_lhs => rw [s,Matrix.mul_smul,mul_one]
    conv_rhs => rw [s,Matrix.smul_mul,one_mul]
  intro central
  have scalar : X ∈ Set.range (Matrix.scalar (Fin 3)) := by
    apply mem_range_scalar_iff_commute_single.mpr
    intro i j ne
    obtain ⟨Y,Z,y,z,e⟩ := split_special H h w hw nz _ (trace_single_eq_of_ne i j 1 ne)
    rw [e]
    show (Y + w • Z) * X = X * (Y + w • Z)
    rw [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
      central Y (special_similitude H y),central Z (special_similitude H z)]
  obtain ⟨c,rfl⟩ := scalar
  rw [Matrix.scalar_apply,← smul_one_eq_diagonal,project_scalar]

end
end ACSP.Picard.Sim.Infinitesimal
