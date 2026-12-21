import ACSP.IntegralPoints

/-!
# The obstruction in a quadratic extension of odd valuation

Let t²=a with v(a) odd. If a unit u satisfies σ(u)=−u, both tu
and u² are fixed and u² is a unit downstairs. Thus a times a unit
is a square, which contradicts the valuation of a.
-/
namespace ACSP.IntegralPoints
open IsDiscreteValuationRing
noncomputable section

variable {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [Algebra R S]

theorem odd_square {a b c : R} (odd : Odd (addVal R a).toNat)
    (unit : IsUnit c) (eq : b^2 = a*c) : False := by
  have h := congrArg (addVal R) eq
  rw [addVal_pow,addVal_mul,addVal_eq_zero_iff.mpr unit,add_zero,
    nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [← h,ENat.toNat_mul,ENat.toNat_ofNat] at odd
  exact Nat.not_even_iff_odd.mpr odd (even_two_mul _)

structure QuadraticRing (R S : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] where
  σ : S ≃ₐ[R] S
  inj : Function.Injective (algebraMap R S)
  fixed : ∀ z, σ z = z → ∃ b, algebraMap R S b = z
  a : R
  odd : Odd (addVal R a).toNat
  t : S
  root : t^2 = algebraMap R S a
  neg : σ t = -t

namespace QuadraticRing
variable (D : QuadraticRing R S)

theorem fixed_unit (u : Sˣ) (hu : D.σ u.val = u.val) :
    ∃ c : R, IsUnit c ∧ algebraMap R S c = u.val := by
  have hi : D.σ u.inv = u.inv := by
    apply mul_left_cancel₀ u.ne_zero
    rw [u.val_inv,← hu,← map_mul,u.val_inv,map_one]
  obtain ⟨c,hc⟩ := D.fixed _ hu
  obtain ⟨b,hb⟩ := D.fixed _ hi
  have inv : c*b = 1 := D.inj (by rw [map_mul,hc,hb,u.val_inv,map_one])
  exact ⟨c,IsUnit.of_mul_eq_one b inv,hc⟩

theorem no_antiunit (u : Sˣ) (hu : D.σ u.val = -u.val) : False := by
  have h : D.σ (u^2).val = (u^2).val := by
    rw [Units.val_pow_eq_pow_val,map_pow,hu,neg_sq]
  obtain ⟨c,unit,hc⟩ := D.fixed_unit _ h
  obtain ⟨b,hb⟩ := D.fixed (D.t * u.val) (by rw [map_mul,D.neg,hu,neg_mul_neg])
  apply odd_square D.odd unit (b := b)
  apply D.inj
  rw [map_pow,hb,mul_pow,D.root,map_mul,hc,Units.val_pow_eq_pow_val]

theorem not_associated {x y : S} (hx : x ≠ 0) (fixed : D.σ x = x)
    (anti : D.σ y = -y) (eq : Associated x y) : False := by
  obtain ⟨u,rfl⟩ := eq
  rw [map_mul,fixed,← mul_neg] at anti
  exact D.no_antiunit u (mul_left_cancel₀ hx anti)

end QuadraticRing
end
end ACSP.IntegralPoints
