import ACSP.OddDiagonalProduct

/-! # Odd order makes the product transform by the interchange character -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix Classical
noncomputable section
variable {W G Y k R Ω : Type} [Group W] [Group G] [Group Y] [Field k]
    [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {ρ : W →* Y} {ε : Quadratic W} {w : W}


namespace SwappingUnit
open rotations
variable (U : SwappingUnit τ ρ w) (ε) [Fintype (rotations ρ ε)]

theorem nonzero : U.product ε ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => (map_ne_zero _).mpr U.nz

theorem whole : IsIntegral R (U.product ε) :=
  IsIntegral.prod _ fun i _ => U.integral.map (τ (lift ρ ε i))

theorem reciprocal : IsIntegral R (U.product ε)⁻¹ := by
  rw [product,← Finset.prod_inv_distrib]
  exact IsIntegral.prod _ fun i _ => by
    rw [← map_inv₀]
    exact U.inverse.map (τ (lift ρ ε i))

theorem invariant {g : W} (h : ε g = 1) : τ g (U.product ε) = U.product ε := by
  rw [U.permute ε g 1 (h.trans (map_one _).symm),map_one]
  rfl

theorem anti (odd : Odd (Fintype.card (rotations ρ ε))) (hw : ε w ≠ 1)
    {g : W} (h : ε g ≠ 1) : τ g (U.product ε) = -U.product ε := by
  rw [U.permute ε g w (quadratic_eq h hw),U.neg]
  simp only [map_neg,Finset.prod_neg,Finset.card_univ,odd.neg_one_pow,neg_one_mul]
  rfl

variable [IsDomain R] [IsDiscreteValuationRing R]
open IsDiscreteValuationRing

include U in
theorem obstruction (odd : Odd (Fintype.card (rotations ρ ε))) (hw : ε w ≠ 1)
    (base : Function.Injective (algebraMap R Ω))
    (fixed : ∀ z, IsIntegral R z → (∀ g, τ g z = z) → ∃ a, algebraMap R Ω a = z)
    (a : R) (v : Odd (addVal R a).toNat) (t : Ω) (root : t^2 = algebraMap R Ω a)
    (act : ∀ g, ε g = 1 ↔ τ g t = t) : False := by
  let z := U.product ε
  have f (g : W) : τ g (z^2) = z^2 := by
    rw [map_pow]
    by_cases h : ε g = 1
    · rw [U.invariant ε h]
    rw [U.anti ε odd hw h,neg_sq]
  obtain ⟨c,hc⟩ := fixed (z^2) ((U.whole ε).pow 2) f
  obtain ⟨d,hd⟩ := fixed (z^2)⁻¹
    (by rw [← inv_pow]; exact (U.reciprocal ε).pow 2) (fun g => by rw [map_inv₀,f])
  have unit : IsUnit c := IsUnit.of_mul_eq_one d (base (by
    rw [map_mul,hc,hd,mul_inv_cancel₀ (pow_ne_zero _ (U.nonzero ε)),map_one]))
  have int : IsIntegral R t := IsIntegral.of_pow (n := 2) (by decide) (by
    rw [root]; exact isIntegral_algebraMap)
  obtain ⟨b,hb⟩ := fixed (t*z) (int.mul (U.whole ε)) (by
    intro g
    rw [map_mul]
    by_cases h : ε g = 1
    · rw [(act g).mp h,U.invariant ε h]
    have sq : (τ g t)^2 = t^2 := by rw [← map_pow,root,AlgEquiv.commutes]
    rw [(eq_or_eq_neg_of_sq_eq_sq _ _ sq).resolve_left (mt (act g).mpr h),
      U.anti ε odd hw h,neg_mul_neg])
  exact IntegralPoints.odd_square v unit (b := b) (base (by rw [map_pow,hb,mul_pow,root,map_mul,hc]))

end SwappingUnit

end
end ACSP.TwoLines
