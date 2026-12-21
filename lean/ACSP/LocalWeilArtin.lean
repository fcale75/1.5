import ACSP.LocalWildUnits

/-! # Arithmetic reciprocity on the Weil group at the auxiliary prime -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])
local notation "D" => G × Multiplicative ℤ


def χUnits (p : ℕ) [Fact p.Prime] : Galois ℚ_[p] →* ℚ_[p]ˣ :=
  (Units.map PadicInt.Coe.ringHom.toMonoidHom).comp (χ p)

theorem χUnits_continuous : Continuous (χUnits p) := by
  apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
  have h : Continuous (fun g : G => (χ p g).val) := Units.continuous_val.comp χ_continuous
  exact continuous_subtype_val.comp h

def uniformizer (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 p (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- For arithmetic Frobenius, degree n contributes p^n and the
action on p-power roots of unity gives the inverse unit component. -/
def artin (p : ℕ) [Fact p.Prime] : weil p →* ℚ_[p]ˣ where
  toFun z := uniformizer p ^ z.val.2.toAdd / χUnits p z.val.1
  map_one' := by
    change uniformizer p ^ (0:ℤ) / χUnits p 1 = 1
    rw [map_one,zpow_zero,div_one]
  map_mul' x y := by
    change uniformizer p ^ (x.val.2.toAdd + y.val.2.toAdd) /
      χUnits p (x.val.1 * y.val.1) = _
    rw [zpow_add,map_mul,mul_div_mul_comm]

theorem artin_continuous : Continuous (artin p) := by
  have ct : Continuous (fun a : Multiplicative ℤ => uniformizer p ^ a.toAdd) :=
    continuous_of_discreteTopology
  exact (ct.comp (continuous_snd.comp continuous_subtype_val)).div'
    (χUnits_continuous.comp (continuous_fst.comp continuous_subtype_val))

theorem artin_wild (u : ℚ_[p]ˣ)
    (principal : ∃ y : PadicInt.subring p, u.val = 1 + (p:ℚ_[p])*y.val) :
    ∃ w ∈ weilWild p, artin p w = u := by
  obtain ⟨y,hy⟩ := principal
  have small : ‖(p:ℚ_[p])*y.val‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) y.property).trans_lt Padic.norm_p_lt_one
  have size : ‖u.val‖ = 1 := by
    rw [hy,norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact small.ne'),
      norm_one,max_eq_left small.le]
  let a : ℤ_[p] := ⟨u.val,size.le⟩
  have unit : IsUnit a := PadicInt.isUnit_iff.mpr size
  have near : ‖unit.unit.val - 1‖ < 1 := by
    rw [IsUnit.unit_spec,PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_one]
    change ‖u.val - 1‖ < 1
    rwa [hy,add_sub_cancel_left]
  obtain ⟨g,hg,e⟩ := wild_units unit.unit near
  refine ⟨_,(toWeil p ⟨g⁻¹,Subgroup.inv_mem _ hg⟩).property,?_⟩
  change uniformizer p ^ (0 : ℤ) / χUnits p g⁻¹ = u
  rw [zpow_zero,map_inv,div_inv_eq_mul,one_mul]
  apply Units.ext
  change ((χ p g).val : ℚ_[p]) = u.val
  rw [e,IsUnit.unit_spec]

end
end ACSP.LocalInertia
