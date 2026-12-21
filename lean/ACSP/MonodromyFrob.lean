import ACSP.MonodromyLine

/-!
# Consequences of Nφ = 2φN in dimension two

After extending the coefficient field, Frobenius transports the
two-dimensional components cyclically. The traces of N multiply
by two, and the determinants by four. Since there are finitely many
components, all these numbers vanish.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
variable {I K : Type} [Finite I] [Field K] [CharZero K]

theorem finite_growth (s : I → I) {r : ℕ} (hr : 2 ≤ r) (x : I → K)
    (step : ∀ i, x (s i) = (r:K) * x i) (i : I) : x i = 0 := by
  have iter (n : ℕ) : x ((s^[n]) i) = ((r^n:ℕ):K) * x i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',step,ih,pow_succ',Nat.cast_mul,mul_assoc]
  by_contra nz
  have inj : Function.Injective (fun n : ℕ => (s^[n]) i) := by
    intro m n eq
    have e := congrArg x eq
    change x ((s^[m]) i) = x ((s^[n]) i) at e
    rw [iter,iter] at e
    exact Nat.pow_right_injective hr (Nat.cast_injective (R := K) (mul_right_cancel₀ nz e))
  have := Finite.of_injective _ inj
  exact not_finite ℕ

theorem square_zero (s : I → I) (φ : I → GL (Fin 2) K) (N : I → Two K)
    (relation : ∀ i, N (s i) * (φ i).val = (2:K) • ((φ i).val * N i)) :
    ∀ i, N i * N i = 0 := by
  have tr : ∀ i, (N i).trace = 0 := by
    apply finite_growth s (show 2 ≤ 2 by decide) (fun i => (N i).trace)
    intro i
    have h := congrArg (fun X : Two K => (X * (φ i).inv).trace) (relation i)
    rw [Matrix.mul_assoc,(φ i).val_inv,Matrix.mul_one,Matrix.smul_mul,trace_smul,
      trace_mul_cycle,(φ i).inv_val,Matrix.one_mul,smul_eq_mul] at h
    simpa only [Nat.cast_ofNat] using h
  have det : ∀ i, (N i).det = 0 := by
    apply finite_growth s (show 2 ≤ 4 by decide) (fun i => (N i).det)
    intro i
    have h := congrArg Matrix.det (relation i)
    rw [det_mul,det_smul,det_mul,Fintype.card_fin,mul_comm (φ i).val.det,← mul_assoc] at h
    have nz := (isUnit_iff_isUnit_det _ |>.mp (φ i).isUnit).ne_zero
    simpa only [show (2:K)^2 = ((4:ℕ):K) by norm_num] using mul_right_cancel₀ nz h
  intro i
  specialize tr i
  specialize det i
  rw [trace_fin_two] at tr
  rw [det_fin_two] at det
  ext a b
  fin_cases a <;> fin_cases b <;> simp only [Matrix.mul_apply,Fin.sum_univ_two,
    Fin.zero_eta,Fin.reduceFinMk,Matrix.zero_apply]
  · linear_combination N i 0 0 * tr - det
  · linear_combination N i 0 1 * tr
  · linear_combination N i 1 0 * tr
  · linear_combination N i 1 1 * tr - det

end
end ACSP.TwoLines
