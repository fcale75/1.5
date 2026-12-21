import ACSP.AdjointLine

/-! # Frobenius on a nilpotent inertia direction -/
namespace ACSP.Adjoint
open Matrix
noncomputable section
variable {k : Type} [Field k] [CharZero k]
local notation "M" => Matrix (Fin 2) (Fin 2) k
local notation "L" => GL (Fin 2) k

omit [CharZero k] in
theorem square_zero {X : M} (t : X.trace = 0) (d : X.det = 0) : X * X = 0 := by
  have ch := X.aeval_self_charpoly
  rw [charpoly_fin_two,t,d] at ch
  simpa only [map_add,map_sub,map_mul,_root_.map_pow,Polynomial.aeval_X,map_zero,
    zero_mul,sub_zero,add_zero,sq] using ch

omit [CharZero k] in
theorem unipotent_power {X : M} (h : X*X = 0) (n : ℕ) :
    (1 + X)^n = 1 + (n:k) • X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,add_mul,one_mul,Matrix.smul_mul,mul_add,mul_one,h,add_zero,
      Nat.cast_succ,add_smul,one_smul]
    abel

theorem singular_power {A : L} (d : (part A.val).det = 0) (n : ℕ) :
    ∃ c : k, A.val ^ n = c • ((A.val.trace/2) • (1:M) + (n:k) • part A.val) := by
  let X := part A.val
  let b := A.val.trace/2
  have h : X * X = 0 := square_zero (trace_part _) d
  have nb : b ≠ 0 := by
    intro e
    have eq : part A.val = A.val := by rw [part,show A.val.trace/2 = 0 from e,zero_smul,sub_zero]
    exact (GeneralLinearGroup.det A).ne_zero ((congrArg Matrix.det eq).symm.trans d)
  have scale : A.val = b • (1 + b⁻¹ • X) := by
    rw [smul_add,smul_inv_smul₀ nb]
    unfold X part b
    abel
  have nil : (b⁻¹ • X) * (b⁻¹ • X) = 0 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,h,smul_zero,smul_zero]
  refine ⟨b^n*b⁻¹,?_⟩
  change A.val^n = _ • (b • (1:M) + (n:k) • X)
  conv_lhs => rw [scale,smul_pow,unipotent_power nil]
  rw [mul_smul,smul_add b⁻¹,inv_smul_smul₀ nb,smul_comm b⁻¹]

theorem scale_by_q {A F : L} {c : k} {q : ℕ} (d : (part A.val).det = 0)
    (rel : F.val * A.val * (F⁻¹).val = c • A.val ^ q) :
    F.val * part A.val = (q:k) • (part A.val * F.val) := by
  obtain ⟨b,hb⟩ := singular_power (A := A) d q
  rw [hb,smul_smul] at rel
  have t := congrArg Matrix.trace rel
  rw [trace_mul_cycle,Units.inv_mul,one_mul,trace_smul,trace_add,trace_smul,trace_smul,
    trace_part,smul_zero,add_zero,trace_one,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul,
    smul_eq_mul,div_mul_cancel₀ _ two_ne_zero] at t
  have nz : A.val.trace ≠ 0 := by
    intro e
    have eq : part A.val = A.val := by rw [part,e,zero_div,zero_smul,sub_zero]
    exact (GeneralLinearGroup.det A).ne_zero ((congrArg Matrix.det eq).symm.trans d)
  have cb : c*b = 1 := mul_right_cancel₀ nz (t.symm.trans (one_mul _).symm)
  rw [cb,one_smul] at rel
  have h := congrArg (fun Y : M => Y * F.val) rel
  simp only [mul_assoc,Units.inv_mul,mul_one,add_mul,Matrix.smul_mul,one_mul] at h
  conv_lhs => rw [part,mul_sub,Matrix.mul_smul,mul_one,h]
  abel

theorem frob_value {A F : L} {a c : k} {q : ℕ}
    (nz : part A.val ≠ 0) (ne : a ≠ 1)
    (eig : part A.val * F.val = a • (F.val * part A.val))
    (rel : F.val * A.val * (F⁻¹).val = c • A.val ^ q) :
    a = -1 ∨ a = (q:k)⁻¹ := by
  by_cases d : (part A.val).det = 0
  · have non : part A.val * F.val ≠ 0 := fun e => nz (by
      rw [← mul_one (part A.val),← F.mul_inv,← mul_assoc,e,zero_mul])
    have h := eig
    rw [scale_by_q d rel,smul_smul] at h
    have mul : a * (q:k) = 1 := smul_left_injective k non
      (h.symm.trans (one_smul _ _).symm)
    exact Or.inr (eq_inv_of_mul_eq_one_left mul)
  have det := congrArg Matrix.det eig
  rw [det_mul,det_smul,det_mul,Fintype.card_fin,mul_comm F.val.det] at det
  have non : F.val.det ≠ 0 := (GeneralLinearGroup.det F).ne_zero
  have sq : a^2 = 1 := mul_right_cancel₀ (mul_ne_zero d non) (det.symm.trans (one_mul _).symm)
  exact Or.inl ((sq_eq_one_iff.mp sq).resolve_left ne)

end
end ACSP.Adjoint
