import ACSP.DegreeIntegralLift

/-! # The square of the determinant gives the degree, including for singular matrices -/
namespace ACSP.Inversion.Index
open Matrix
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (δ : Matrix I I ℤ →* ℕ)
    (diag : ∀ d : I → ℤ, (δ (diagonal d) : ℤ) = ∏ i, (d i)^2)

include diag

theorem degreeLift.transvection_matrix (t : TransvectionStruct I ℚ) :
    degreeLift δ t.toMatrix := by
  obtain ⟨i,j,h,q⟩ := t
  let d (k : I) : ℤ := if i = k then 1 else q.den
  let e (k : I) : ℤ := if i = k then q.den else 1
  refine ⟨q.den,q.den_ne_zero,diagonal d * transvection i j q.num * diagonal e,
    clear_transvection i j h q,?_⟩
  rw [map_mul,map_mul,transvection_degree δ i j h,mul_one,Nat.cast_mul,diag,diag,
    det_mul,det_mul,det_transvection_of_ne i j h,mul_one,det_diagonal,det_diagonal,
    Finset.prod_pow,Finset.prod_pow,mul_pow]

theorem degreeLift.all_matrices (A : Matrix I I ℚ) : degreeLift δ A :=
  diagonal_transvection_induction (degreeLift δ) A
    (fun d _ => degreeLift.diagonal_matrix δ diag d)
    (degreeLift.transvection_matrix δ diag) (fun _ _ => degreeLift.mul δ)

theorem elliptic_power_degree (M : Matrix I I ℤ) : (δ M : ℤ) = M.det^2 := by
  obtain ⟨n,hn,N,e,h⟩ := degreeLift.all_matrices δ diag (M.map (Int.castRingHom ℚ))
  have eq : N = diagonal (fun _ => (n : ℤ)) * M := by
    ext i j
    have q := congrArg (fun A : Matrix I I ℚ => A i j) e
    rw [diagonal_mul]
    simp only [map_apply,Int.coe_castRingHom,Matrix.smul_apply,smul_eq_mul] at q
    exact_mod_cast q
  rw [eq,map_mul,Nat.cast_mul,diag,det_mul,mul_pow,det_diagonal,Finset.prod_pow] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr
    (fun _ _ => (Nat.cast_ne_zero.mpr hn : (n : ℤ) ≠ 0)))) h

end
end ACSP.Inversion.Index
