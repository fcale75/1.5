import ACSP.ReducedNormShells

/-! # Expansion of the dual zeta integral for a mean-zero test -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
variable [MeasurableSpace A] [BorelSpace A] (μ : Measure A)
    (norm : ∀ x, ‖x‖ = C.absolute x)
    {ψ : v.adicCompletion F →+ Additive ℂˣ} {f b : A → ℂ}

/-- For X = q^(-s), the dual weight against additive Haar measure
is |nrd y|^(-1/2-s). The exponent j is minus the valuation of nrd y.
The value at zero is immaterial since the Fourier transform vanishes there. -/
def dualIntegrand (ψ : Kᵥ →+ Additive ℂˣ) (f b : A → ℂ) (X : ℂ) (y : A) : ℂ :=
  traceFourier C μ ψ f y * b y⁻¹ *
    (((Real.sqrt v.asIdeal.absNorm : ℂ)⁻¹ * X) ^ log (Valued.v (C.nrd y)))

include norm in
theorem dual_integral (triv : ∀ z ∈ Oᵥ, ψ z = 0) (test : principalTest μ f)
    (X : ℂ) (hi : Integrable (dualIntegrand C μ ψ f b X) μ) :
    (∫ y, dualIntegrand C μ ψ f b X y ∂μ) =
      ∑' j : ℕ, (Real.sqrt v.asIdeal.absNorm : ℂ)⁻¹ ^ j * dualShell C μ ψ f b j * X^j := by
  have h (y : A) (hy : y ∉ ⋃ j : ℕ, shell C j) : dualIntegrand C μ ψ f b X y = 0 := by
    rw [dualIntegrand,traceFourier_below C μ norm triv test y hy,zero_mul,zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h,
    integral_iUnion (measurable_shell C norm) (disjoint_shells C) hi.integrableOn]
  apply tsum_congr
  intro j
  let g := fun y => traceFourier C μ ψ f y * b y⁻¹
  let c := (Real.sqrt v.asIdeal.absNorm : ℂ)⁻¹
  have eq : Set.EqOn (dualIntegrand C μ ψ f b X) (fun y => g y * ((c * X)^j)) (shell C j) := by
    intro y hy
    change Valued.v (C.nrd y) = exp (j : ℤ) at hy
    rw [dualIntegrand,hy,log_exp,zpow_natCast]
  rw [setIntegral_congr_fun (measurable_shell C norm j) eq,integral_mul_const,
    dualShell,integral_indicator (measurable_shell C norm j),mul_pow]
  change (∫ y in shell C j, g y ∂μ) * (c^j * X^j) = c^j * (∫ y in shell C j, g y ∂μ) * X^j
  ring

end
end ACSP.OddDivision
