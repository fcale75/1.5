import ACSP.DivisionDensityAction

/-! # Multiplicative Haar measure on the quaternion division group -/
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
variable [MeasurableSpace Aˣ] [BorelSpace Aˣ]

include norm in
theorem zeta_left : (normalizedZetaMeasure C μ).IsMulLeftInvariant := by
  constructor
  intro u
  ext s hs
  let val := (Units.val : Aˣ → A)
  have emb : MeasurableEmbedding val := Units.isOpenEmbedding_val.measurableEmbedding
  have eq : val '' ((u * ·) ⁻¹' s) = (fun x : A => u • x) ⁻¹' (val '' s) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨u*y,hy,rfl⟩
    rintro ⟨y,hy,h⟩
    refine ⟨u⁻¹*y,?_,?_⟩
    · change u * (u⁻¹ * y) ∈ s
      rwa [mul_inv_cancel_left]
    change u⁻¹ • val y = x
    rw [h,inv_smul_smul]
  rw [Measure.map_apply (show Measurable (fun x => u * x) from (continuous_const.mul continuous_id).measurable) hs,
    normalizedZetaMeasure,emb.comap_apply,emb.comap_apply,eq]
  apply invariant_density C norm μ u (emb.measurableSet_image' hs)
  rintro ⟨y,_,h⟩
  exact y.ne_zero h

open ClassSet
variable [IsUltrametricDist A]

include norm in
omit [μ.IsAddHaarMeasure] in
theorem principal_volume :
    normalizedZetaMeasure C μ (principalSubgroup A : Set Aˣ) =
      μ (Units.val '' (principalSubgroup A : Set Aˣ)) := by
  have emb : MeasurableEmbedding (Units.val : Aˣ → A) :=
    Units.isOpenEmbedding_val.measurableEmbedding
  have meas := ((compact_principal_units A).image Units.continuous_val).measurableSet
  rw [normalizedZetaMeasure,emb.comap_apply,withDensity_apply _ meas,← setLIntegral_one]
  apply setLIntegral_congr_fun meas
  rintro _ ⟨u,hu,rfl⟩
  have hv : Valued.v (C.nrd u.val) = 1 := by
    rw [← Valued.toNormedField.norm_eq_one_iff,← Real.sq_sqrt (norm_nonneg _),
      ← absolute,← norm,small_unit (x := u.val) hu,one_pow]
  simp [zetaDensity,normIndex,hv]

include norm in
theorem multiplicative_haar : (normalizedZetaMeasure C μ).IsHaarMeasure := by
  have := zeta_left C norm μ
  have op : IsOpen (principalSubgroup A : Set Aˣ) :=
    isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const
  have ne : (principalSubgroup A : Set Aˣ).Nonempty := ⟨1,(principalSubgroup A).one_mem⟩
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior _ _
    (compact_principal_units A) (op.interior_eq.symm ▸ ne)
  · rw [principal_volume C norm μ]
    exact ((Units.isOpenEmbedding_val.isOpenMap _ op).measure_pos μ (ne.image _)).ne'
  rw [principal_volume C norm μ]
  exact ((compact_principal_units A).image Units.continuous_val).measure_lt_top.ne

end
end ACSP.OddDivision
