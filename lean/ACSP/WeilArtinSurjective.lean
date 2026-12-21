import ACSP.WeilArithmeticLift
import ACSP.WeilInertiaUnits

/-! # Surjectivity of arithmetic reciprocity on the Weil group -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])
local notation "D" => G × Multiplicative ℤ



theorem lift_degree (n : ℤ) : ∃ w : weil p, w.val.2.toAdd = n := by
  obtain ⟨z,h⟩ := arithmetic_degree_one (p := p)
  let d := (MonoidHom.snd (Galois ℚ_[p]) (Multiplicative ℤ)).comp (weil p).subtype
  change d z = Multiplicative.ofAdd (1:ℤ) at h
  refine ⟨z ^ n,?_⟩
  change (d (z ^ n)).toAdd = n
  rw [map_zpow,h]
  simp

theorem artin_surjective : Function.Surjective (artin p) := by
  intro x
  obtain ⟨w,hw⟩ := lift_degree (p := p) x.val.valuation
  have zero : (x / artin p w).val.valuation = 0 := by
    rw [Units.val_div_eq_div_val,div_eq_mul_inv,Padic.valuation_mul x.ne_zero
      (inv_ne_zero (artin p w).ne_zero),Padic.valuation_inv,Picard.Sim.artin_degree,hw,add_neg_cancel]
  obtain ⟨u,_,hu⟩ := (artin_degree_zero_iff _).mpr zero
  exact ⟨u*w,by rw [map_mul,hu,div_mul_cancel]⟩

end
end ACSP.LocalInertia

