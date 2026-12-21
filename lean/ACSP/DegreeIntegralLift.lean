import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Tactic.Ring

/-! # Degree on the integral endomorphisms of a power of an elliptic curve -/
namespace ACSP.Inversion.Index
open Matrix
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A positive integral multiple satisfies the desired degree formula. -/
def degreeLift (δ : Matrix I I ℤ →* ℕ) (A : Matrix I I ℚ) : Prop :=
  ∃ (n : ℕ) (_ : n ≠ 0) (M : Matrix I I ℤ), M.map (Int.castRingHom ℚ) = (n : ℚ) • A ∧
    (δ M : ℤ) = M.det^2

variable (δ : Matrix I I ℤ →* ℕ)
    (diag : ∀ d : I → ℤ, (δ (diagonal d) : ℤ) = ∏ i, (d i)^2)

theorem degreeLift.mul {A B : Matrix I I ℚ} (ha : degreeLift δ A) (hb : degreeLift δ B) :
    degreeLift δ (A * B) := by
  obtain ⟨n,hn,M,e,a⟩ := ha
  obtain ⟨m,hm,N,f,b⟩ := hb
  refine ⟨n*m,mul_ne_zero hn hm,M*N,?_,?_⟩
  · rw [Matrix.map_mul,e,f,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Nat.cast_mul]
  · rw [map_mul,Nat.cast_mul,a,b,det_mul,mul_pow]

include diag in
theorem degreeLift.diagonal_matrix (d : I → ℚ) : degreeLift δ (diagonal d) := by
  let A := diagonal d
  let u (i : I) := A.num i i
  refine ⟨A.den,A.den_ne_zero,diagonal u,?_,?_⟩
  · ext i j
    by_cases h : i = j
    · subst j
      have e := (div_eq_iff (Nat.cast_ne_zero (R := ℚ) |>.mpr A.den_ne_zero)).mp
        (A.num_div_den i i)
      rw [map_apply,diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,mul_comm]
      exact e
    · simp [h]
  · rw [diag,det_diagonal,Finset.prod_pow]

theorem transvection_degree (i j : I) (h : i ≠ j) (a : ℤ) :
    δ (transvection i j a) = 1 := by
  apply Nat.eq_one_of_mul_eq_one_right (n := δ (transvection i j (-a)))
  rw [← map_mul,transvection_mul_transvection_same i j h,add_neg_cancel]
  simp [transvection]

theorem clear_transvection (i j : I) (h : i ≠ j) (q : ℚ) :
    let d (k : I) : ℤ := if i = k then 1 else q.den
    let e (k : I) : ℤ := if i = k then q.den else 1
    (diagonal d * transvection i j q.num * diagonal e).map (Int.castRingHom ℚ) =
      (q.den : ℚ) • transvection i j q := by
  intro d e
  ext u v
  rw [map_apply,mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  by_cases a : u = v
  · subst v
    by_cases b : i = u
    · subst u
      simp [transvection,h.symm,d,e]
    · simp [transvection,b,d,e]
  · by_cases b : i = u ∧ j = v
    · obtain ⟨rfl,rfl⟩ := b
      simp [transvection,one_apply,h,d,e,mul_comm (q.den : ℚ),Rat.mul_den_eq_num]
    · simp [transvection,one_apply,b,a]

end
end ACSP.Inversion.Index
