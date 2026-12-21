import ACSP.DivisionMultiplicativeHaar
import ACSP.DivisionGodementJacquet

/-! # Independence of the choice of multiplicative Haar measure -/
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
variable [MeasurableSpace Aˣ] [BorelSpace Aˣ] (ν ν' : Measure Aˣ)
    [ν.IsHaarMeasure] [ν'.IsHaarMeasure]

omit [MeasurableSpace A] [BorelSpace A] in
theorem gjIntegral_scale (f b : A → ℂ) (X : ℂ) :
    gjIntegral C ν' f b X = Measure.haarScalarFactor ν' ν • gjIntegral C ν f b X := by
  have : LocallyCompactSpace Aˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have : SecondCountableTopology Aˣ := Units.isEmbedding_val₀.secondCountableTopology
  unfold gjIntegral
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul ν' ν,integral_smul_nnreal_measure]

omit [μ.IsAddHaarMeasure] [BorelSpace A] in
theorem gjEquation.changeHaar {ψ : v.adicCompletion F →+ Additive ℂˣ}
    {b : A → ℂ} {T : LocalInertia.InertialData (v.adicCompletion F)}
    (h : gjEquation C μ ν ψ b T) : gjEquation C μ ν' ψ b T := by
  obtain ⟨P,Q,ε,fac,nz,h⟩ := h
  refine ⟨P,Q,ε,fac,nz,?_⟩
  intro f test dual X ne
  rw [gjIntegral_scale C ν ν',gjIntegral_scale C ν ν' f b X,
    mul_smul_comm,mul_smul_comm,h f test dual X ne]

end
end ACSP.OddDivision
