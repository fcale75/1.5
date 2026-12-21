import ACSP.TorusNormalization

/-! # Normalized induction for the upper triangular Borel of GL₃

The half modulus at diag(a,b,c) is |a/c|. In particular its inverse
uses p and p⁻¹, so there is no choice of a square root in the field
of coefficients. The common multiplier contributes nothing.
-/
namespace ACSP.Picard.Sim
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k I : Type} [Field k] [Fintype I]

def inverseHalf (q : kˣ) (_ : I) : Fin 3 → kˣ := ![q,1,q⁻¹]

def halfModulus (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (q : kˣ) :
    Torus ℚ_[p] I →* kˣ := (torusTwist 1 (inverseHalf q))⁻¹

def absValue (q : kˣ) (x : ℚ_[p]ˣ) : kˣ := q ^ (-x.val.valuation)

theorem abs_div (q : kˣ) (x y : ℚ_[p]ˣ) :
    absValue q (x/y) = absValue q x / absValue q y := by
  rw [absValue,absValue,absValue,div_eq_mul_inv,Units.val_mul,
    Padic.valuation_mul x.ne_zero (y⁻¹).ne_zero,Units.val_inv_eq_inv_val,
    Padic.valuation_inv,neg_add_rev,neg_neg,add_comm,zpow_add,div_eq_mul_inv,zpow_neg,zpow_neg,inv_inv]

theorem half_eval (q : kˣ) (x : Torus ℚ_[p] I) :
    halfModulus p I q x = ∏ i, absValue q (x.2 i 0 / x.2 i 2) := by
  simp only [halfModulus,MonoidHom.inv_apply,torusTwist,MonoidHom.coe_mk,
    OneHom.coe_mk,one_zpow,one_mul,← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [abs_div]
  simp [Fin.prod_univ_succ,inverseHalf,absValue,div_eq_mul_inv,mul_comm]

theorem half_square (q : kˣ) (x : Torus ℚ_[p] I) :
    (halfModulus p I q x)^2 = ∏ i, (absValue q (x.2 i 0 / x.2 i 1) *
      absValue q (x.2 i 0 / x.2 i 2) * absValue q (x.2 i 1 / x.2 i 2)) := by
  rw [half_eval,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  simp only [abs_div,sq]
  rw [mul_comm (absValue q (x.2 i 0) / absValue q (x.2 i 1)) (absValue q (x.2 i 0) / absValue q (x.2 i 2)),mul_assoc,div_mul_div_cancel]

theorem normalize_cancel (q : kˣ) (ξ : Torus ℚ_[p] I →* kˣ) :
    halfModulus p I q * normalized 1 (inverseHalf q) ξ = ξ :=
  by
    ext x
    simp [halfModulus,normalized]

end
end ACSP.Picard.Sim
