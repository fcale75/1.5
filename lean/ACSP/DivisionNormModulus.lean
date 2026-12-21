import ACSP.DivisionHaarDilation

/-! # Left multiplication by x scales additive volume by |nrd x|²

The square of x has the same norm as the central scalar nrd x.
Comparison of the images of one ball therefore suffices. -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero IsLocalRing
open scoped Pointwise NNReal ENNReal
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "kᵥ" => ResidueField (v.adicCompletionIntegers F)
local notation "qv" => v.asIdeal.absNorm
local notation "scalar" => Units.map (RingHom.toMonoidHom (algebraMap (v.adicCompletion F) A))
variable (norm : ∀ x, ‖x‖ = C.absolute x) [ProperSpace A]

include norm in
theorem division_modulus (u : Aˣ) :
    distribHaarChar A u = ((qv : ℝ≥0)^2) ^ normIndex C u.val := by
  obtain ⟨π,hp⟩ := LocalGroups.Standard.exists_uniformizer v
  let j := normIndex C u.val
  have nz := Valued.v.ne_zero_iff.mpr (mt (C.nrd_eq_zero u.val).mp u.ne_zero)
  have hv : Valued.v (π^(-j)).val = Valued.v (C.nrd u.val) := by
    rw [Units.val_zpow_eq_zpow_val,map_zpow₀,hp,← exp_zsmul,zsmul_eq_mul,Int.cast_id,
      mul_neg_one,neg_neg]
    exact exp_log nz
  have hn : ‖(u^2).val‖ = ‖(scalar (π^(-j))).val‖ := by
    change _ = ‖algebraMap Kᵥ A (π^(-j)).val‖
    rw [norm (algebraMap Kᵥ A _),C.absolute_scalar,Units.val_pow_eq_pow_val,norm_pow,
      norm u.val,absolute,Real.sq_sqrt (norm_nonneg _)]
    rw [le_antisymm_iff,Valued.toNormedField.norm_le_iff,Valued.toNormedField.norm_le_iff,hv]
    exact ⟨le_rfl,le_rfl⟩
  have eq := same_dilation _ _ hn
  let χ := (distribHaarChar A : Aˣ →* ℝ≥0)
  have hz (a : Aˣ) (n : ℤ) : χ (a^n) = χ a ^ n := by
    rw [← MonoidHom.coe_toHomUnits,map_zpow,Units.val_zpow_eq_zpow_val,MonoidHom.coe_toHomUnits]
  rw [map_pow,map_zpow] at eq
  change χ u ^ 2 = χ ((scalar π)^(-j)) at eq
  rw [hz,show χ (scalar π) = _ from uniformizer_dilation C norm π hp,
    inv_pow,zpow_neg,inv_zpow,inv_inv] at eq
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [eq,show (4:ℕ) = 2*2 from rfl,pow_mul]
  generalize (qv : ℝ≥0)^2 = a
  change (a^2)^j = (a^j)^2
  rw [← zpow_natCast,← zpow_natCast (a ^ j),← zpow_mul,← zpow_mul,mul_comm]

end
end ACSP.OddDivision
