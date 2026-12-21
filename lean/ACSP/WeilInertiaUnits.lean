import ACSP.ArtinDegree
import ACSP.WeilCompactOpen

/-! # Reciprocity maps the degree-zero subgroup onto all p-adic units -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])
local notation "D" => G × Multiplicative ℤ



theorem artin_on_inertia (x : ℚ_[p]ˣ) (v : x.val.valuation = 0) :
    ∃ g ∈ inertia ℚ_[p], χUnits p g = x := by
  have h : ‖x.val‖ = 1 := by rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero,v,neg_zero,zpow_zero]
  let y : ℤ_[p] := ⟨x.val,h.le⟩
  have u : IsUnit y := PadicInt.isUnit_iff.mpr h
  obtain ⟨g,hg,e⟩ := χ_onto u.unit
  refine ⟨g,hg,Units.ext ?_⟩
  change ((χ p g).val : ℚ_[p]) = _
  rw [e,IsUnit.unit_spec]

theorem artin_degree_zero_iff (x : ℚ_[p]ˣ) :
    (∃ w : weil p, w.val.2 = 1 ∧ artin p w = x) ↔ x.val.valuation = 0 := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [Picard.Sim.artin_degree,hw]
    rfl
  · intro v
    obtain ⟨g,hg,e⟩ := artin_on_inertia x⁻¹ (by rw [Units.val_inv_eq_inv_val,Padic.valuation_inv,v,neg_zero])
    refine ⟨⟨(g,1),at_zero hg⟩,rfl,?_⟩
    change uniformizer p ^ (0:ℤ) / χUnits p g = x
    rw [zpow_zero,e,one_div,inv_inv]

end
end ACSP.LocalInertia

