import ACSP.ParameterIntegralEquation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Normalization of multiplicative measure for quaternion zeta integrals

Write j for minus the valuation of the reduced norm. On the shell j,
the density of multiplicative measure relative to additive measure is
q^(-2j). Its value at zero has no effect on additive Haar integrals. -/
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

def normIndex (x : A) : ℤ := log (Valued.v (C.nrd x))

def zetaDensity (x : A) : ℝ≥0 := ((qv : ℝ≥0)⁻¹ ^ 2) ^ normIndex C x

include norm in
theorem measurable_normIndex : Measurable (normIndex C) := by
  let : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  let : Countable (WithZero (Multiplicative ℤ)) := inferInstanceAs (Countable (Option (Multiplicative ℤ)))
  let : MeasurableSpace (WithZero (Multiplicative ℤ)) := ⊤
  have h : Measurable (fun x : A => Valued.v (C.nrd x)) := by
    apply measurable_to_countable
    intro y
    have eq : (fun x : A => Valued.v (C.nrd x)) ⁻¹' {Valued.v (C.nrd y)} =
        {x : A | ‖x‖ = ‖y‖} := by
      ext x
      change Valued.v (C.nrd x) = Valued.v (C.nrd y) ↔ ‖x‖ = ‖y‖
      simp only [le_antisymm_iff, ← not_lt, reduced_lt C norm]
    rw [eq]
    exact (isClosed_eq continuous_norm continuous_const).measurableSet
  exact (show Measurable (log : WithZero (Multiplicative ℤ) → ℤ) from
    fun _ _ => trivial).comp h

include norm in
theorem measurable_zetaDensity : Measurable (zetaDensity C) :=
  (measurable_of_countable (fun j : ℤ => ((qv : ℝ≥0)⁻¹ ^ 2) ^ j)).comp
    (measurable_normIndex C norm)

variable [MeasurableSpace Aˣ] [BorelSpace Aˣ] (ν : Measure Aˣ)

def zetaNormalization : Prop :=
  ν.map Units.val = μ.withDensity (fun x => (zetaDensity C x : ℝ≥0∞))

include norm in
theorem zeta_change [ProperSpace A] (h : zetaNormalization C μ ν) (g : A → ℂ) :
    (∫ u : Aˣ, g u.val ∂ν) =
      ∫ x : A, (((qv : ℂ)⁻¹ ^ 2) ^ normIndex C x) * g x ∂μ := by
  rw [← (Units.isOpenEmbedding_val.measurableEmbedding).integral_map g,h,
    integral_withDensity_eq_integral_smul (measurable_zetaDensity C norm)]
  congr 1
  funext x
  simp only [NNReal.smul_def,Complex.real_smul,zetaDensity,NNReal.coe_zpow,
    NNReal.coe_pow,NNReal.coe_inv,NNReal.coe_natCast,Complex.ofReal_zpow,
    Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast]

end
end ACSP.OddDivision
