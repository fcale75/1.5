import ACSP.DivisionZetaMeasure

/-! # The measure on the units defined by the reduced norm density -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero LocalInertia
open scoped NNReal ENNReal
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
variable [MeasurableSpace A] [BorelSpace A] (μ : Measure A)
    (norm : ∀ x, ‖x‖ = C.absolute x)
local notation "qv" => v.asIdeal.absNorm
local notation "r" => (Real.sqrt v.asIdeal.absNorm : ℂ)
open Filter Topology

include norm in
omit [MeasurableSpace A] [BorelSpace A] in
theorem origin_accumulates : (𝓝[≠] (0 : A)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u,pu,hu⟩ := NormedField.exists_norm_lt Kᵥ hε
  let x := algebraMap Kᵥ A u
  have hx : ‖x‖ = ‖u‖ := (norm x).trans (C.absolute_scalar u)
  exact ⟨x,norm_pos_iff.mp (hx.symm ▸ pu),by rw [dist_zero_left,hx]; exact hu⟩

variable [MeasurableSpace Aˣ] [BorelSpace Aˣ]

def normalizedZetaMeasure : Measure Aˣ :=
  (μ.withDensity (fun x => (zetaDensity C x : ℝ≥0∞))).comap Units.val

include norm in
theorem zeta_normalized [ProperSpace A] [μ.IsAddHaarMeasure] :
    zetaNormalization C μ (normalizedZetaMeasure C μ) := by
  have : (𝓝[≠] (0 : A)).NeBot := origin_accumulates C norm
  unfold zetaNormalization normalizedZetaMeasure
  rw [Units.isOpenEmbedding_val.measurableEmbedding.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (withDensity_absolutelyContinuous μ _).ae_le
  change ∀ᵐ x : A ∂μ, x ∈ Set.range (Units.val : Aˣ → A)
  rw [ae_iff]
  apply measure_mono_null _ (measure_singleton (0 : A))
  intro x hx
  change x = 0
  by_contra ne
  exact hx ⟨Units.mk0 x ne,rfl⟩

end
end ACSP.OddDivision
