import ACSP.PowerEndomorphism

/-! # Euler polynomials relative to a product principal polarization -/
namespace ACSP.Inversion.Index
open Matrix
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
    {R : Type} [Ring R] (ι : Matrix I I ℤ →+* R)

/-- Here R denotes the endomorphism ring of a power of E. Use the product
principal polarization to identify its dual with itself. Bundle classes
are written additively and δ is zero for non-isogenies. -/
structure PowerRR (ι : Matrix I I ℤ →+* R) (Pic : Type) [AddCommGroup Pic] where
  δ : R →* ℕ
  diag : ∀ d : I → ℤ, (δ (ι (diagonal d)) : ℤ) = ∏ i, (d i)^2
  polar : Pic →+ R
  principal : Pic
  product_eq : polar principal = 1
  χ : Pic → ℤ
  rr : ∀ L, (χ L)^2 = (δ (polar L) : ℤ)

variable {ι} {Pic : Type} [AddCommGroup Pic] (D : PowerRR ι Pic)
    {T : Matrix I I ℝ} {P : Polynomial ℝ} {L : Pic}

theorem PowerRR.twists (rep : represents ι (D.polar L) T)
    (eval : ∀ n : ℕ, P.eval (n : ℝ) = (D.χ (n • D.principal + L) : ℝ)) (n : ℕ) :
    P.eval (n : ℝ) ^ 2 = (scalar I (n : ℝ) + T).det ^ 2 := by
  rw [eval, ← Int.cast_pow,D.rr,Int.cast_natCast,map_add,map_nsmul,D.product_eq,nsmul_eq_mul,mul_one]
  exact represents.degree ι D.δ D.diag (rep.twist n)

theorem PowerRR.polynomial (rep : represents ι (D.polar L) T)
    (eval : ∀ n : ℕ, P.eval (n : ℝ) = (D.χ (n • D.principal + L) : ℝ))
    (monic : P.Monic) : P = (-T).charpoly := by
  have h : P^2 = (-T).charpoly^2 := by
    simpa only [map_one,one_mul] using euler_square P T (degree := 1)
      (fun n => by rw [one_mul]; exact D.twists rep eval n)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  · have bad := monic.leadingCoeff
    rw [h,Polynomial.leadingCoeff_neg,(Matrix.charpoly_monic _).leadingCoeff] at bad
    norm_num at bad

theorem PowerRR.fourth_poincare {φ : R} (rep : represents ι φ T)
    (graph : D.polar L = 2 • φ) :
    represents ι (D.polar (4 • L)) ((8 : ℝ) • T) := by
  rw [map_nsmul,graph,← mul_smul]
  simpa using rep.scale 8

end
end ACSP.Inversion.Index
