import ACSP.DivisionNormModulus

/-! # Cancellation between the Jacobian and the reduced norm density -/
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
variable (norm : ∀ x, ‖x‖ = C.absolute x)
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure] [ProperSpace A]

omit [StarRing A] in
theorem push_additive (u : Aˣ) :
    μ.map (fun x : A => u • x) = (distribHaarChar A u⁻¹ : ℝ≥0∞) • μ := by
  ext s hs
  have eq : (fun x : A => u • x) ⁻¹' s = u⁻¹ • s := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem,inv_inv]
    rfl
  rw [Measure.map_apply (continuous_const_smul u).measurable hs,eq,
    Measure.smul_apply,smul_eq_mul,distribHaarChar_mul]

include norm in
omit [MeasurableSpace A] [BorelSpace A] in
theorem density_mul (u : Aˣ) {x : A} (hx : x ≠ 0) :
    zetaDensity C (u • x) = distribHaarChar A u⁻¹ * zetaDensity C x := by
  have a : Valued.v (C.nrd u.val) ≠ 0 :=
    Valued.v.ne_zero_iff.mpr (mt (C.nrd_eq_zero _).mp u.ne_zero)
  have b : Valued.v (C.nrd x) ≠ 0 :=
    Valued.v.ne_zero_iff.mpr (mt (C.nrd_eq_zero _).mp hx)
  have c : (qv : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  have inv : distribHaarChar A u⁻¹ = (distribHaarChar A u)⁻¹ := by
    let χ := (distribHaarChar A : Aˣ →* ℝ≥0).toHomUnits
    change (χ u⁻¹).val = (χ u).val⁻¹
    rw [map_inv,Units.val_inv_eq_inv_val]
  change zetaDensity C (u.val*x) = _
  rw [inv,division_modulus C norm u]
  simp only [zetaDensity,normIndex,C.nrd_mul,map_mul,log_mul a b,
    zpow_add₀ (pow_ne_zero 2 c),inv_pow,inv_zpow,mul_inv]

include norm in
theorem invariant_density (u : Aˣ) {s : Set A} (hs : MeasurableSet s) (nz : 0 ∉ s) :
    let ρ := fun x => (zetaDensity C x : ℝ≥0∞)
    μ.withDensity ρ ((fun x => u • x) ⁻¹' s) = μ.withDensity ρ s := by
  intro ρ
  let c := (distribHaarChar A u⁻¹ : ℝ≥0∞)
  have cn : c ≠ 0 := ENNReal.coe_ne_zero.mpr distribHaarChar_pos.ne'
  have cf : c ≠ ∞ := ENNReal.coe_ne_top
  have hm : Measurable ρ := (measurable_zetaDensity C norm).coe_nnreal_ennreal
  have act : Measurable (fun x : A => u • x) := (continuous_const_smul u).measurable
  have pre := hs.preimage act
  rw [withDensity_apply _ pre,withDensity_apply _ hs]
  apply (ENNReal.mul_right_inj cn cf).mp
  rw [← lintegral_const_mul _ hm]
  have eq := setLIntegral_map (μ := μ) hs hm act
  rw [push_additive μ u,setLIntegral_smul_measure,smul_eq_mul] at eq
  rw [show c * _ = _ from eq]
  apply setLIntegral_congr_fun pre
  intro x hx
  have nx : x ≠ 0 := by
    rintro rfl
    apply nz
    simpa only [Set.mem_preimage,smul_zero] using hx
  simp only [ρ,c,density_mul C norm u nx,ENNReal.coe_mul]

end
end ACSP.OddDivision
