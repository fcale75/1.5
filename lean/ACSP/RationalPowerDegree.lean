import ACSP.PowerRiemannRoch

/-! # Detecting the matrix of an integral endomorphism in the isogeny category -/
namespace ACSP.Inversion.Index
open Matrix
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
    {R : Type} [Ring R] (ι : Matrix I I ℤ →+* R)
variable {Q : Type} [Ring Q] (ρ : R →+* Q) (η : Matrix I I ℚ →+* Q)
    (inj : Function.Injective ρ)
    (compat : ∀ A, ρ (ι A) = η ((Int.castRingHom ℚ).mapMatrix A))

include inj compat in
theorem represents.of_rational {φ : R} {T : Matrix I I ℚ} (eq : ρ φ = η T) :
    represents ι φ ((Rat.castHom ℝ).mapMatrix T) := by
  have q : (Int.castRingHom ℚ).mapMatrix T.num = T.den • T := by
    ext i j
    have a := (div_eq_iff (Nat.cast_ne_zero (R := ℚ) |>.mpr T.den_ne_zero)).mp
      (T.num_div_den i j)
    rw [RingHom.mapMatrix_apply,map_apply,Matrix.smul_apply, nsmul_eq_mul,mul_comm]
    exact a
  refine ⟨T.den,T.den_ne_zero,T.num,inj ?_,?_⟩
  · rw [compat,q,map_nsmul,map_mul,map_natCast,eq,nsmul_eq_mul]
  · have e := congrArg (Rat.castHom ℝ).mapMatrix q
    rw [map_nsmul] at e
    rw [Nat.cast_smul_eq_nsmul,← e]
    ext i j
    simp

variable {ι ρ η}
theorem represents.by_transport {φ : R} {T : Matrix I I ℚ} {m n : ℕ}
    (inj : Function.Injective ρ)
    (compat : ∀ A, ρ (ι A) = η ((Int.castRingHom ℚ).mapMatrix A))
    (transport : ρ φ = (n : Q) * (m • η T) * (n : Q)) :
    represents ι φ ((((n : ℝ)^2) * m) • (Rat.castHom ℝ).mapMatrix T) := by
  have h : ρ φ = η ((n^2 * m) • T) := by
    rw [transport,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,
      (Nat.cast_commute n ((n : Q) * ((m : Q) * η T))).eq.symm]
    simp only [pow_two,mul_assoc]
  have e := represents.of_rational ι ρ η inj compat h
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul,Nat.cast_pow] at e
  exact e

end
end ACSP.Inversion.Index
