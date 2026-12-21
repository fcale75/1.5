import ACSP.DivisionZetaMeasure

/-! # Normalized Godement–Jacquet integrals for Dˣ

For X = q^(-s) the factor |nrd|^(s+1/2) is (√q / X)^j.
The dual variable is q⁻¹ / X and the coefficient is evaluated at the inverse.
-/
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
variable [MeasurableSpace Aˣ] [BorelSpace Aˣ] (ν : Measure Aˣ)

def gjIntegral (f b : A → ℂ) (X : ℂ) : ℂ :=
  ∫ u : Aˣ, f u.val * b u.val * ((r * X⁻¹) ^ normIndex C u.val) ∂ν

omit [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
theorem sqrt_card_square : r ^ 2 = (qv : ℂ) := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

include norm in
theorem gj_direct [ProperSpace A] (h : zetaNormalization C μ ν) (f b : A → ℂ) (X : ℂ) :
    gjIntegral C ν f b X = ∫ x, directIntegrand C f b X x ∂μ := by
  let g := fun x : A => f x * b x * ((r * X⁻¹) ^ normIndex C x)
  change (∫ u : Aˣ, g u.val ∂ν) = _
  rw [zeta_change C μ norm ν h]
  congr 1
  funext x
  have eq : (qv : ℂ)⁻¹ ^ 2 * (r * X⁻¹) = r⁻¹ ^ 3 * X⁻¹ := by
    have nz : (qv : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
    have nn : r ≠ 0 := by
      intro hh
      apply nz
      rw [← sqrt_card_square (v := v),hh]; norm_num
    rw [← sqrt_card_square (v := v)]
    field_simp
  dsimp only [g,directIntegrand]
  rw [mul_left_comm,← mul_zpow,eq]
  rfl

include norm in
theorem gj_dual [ProperSpace A] (h : zetaNormalization C μ ν) (ψ : Kᵥ →+ Additive ℂˣ)
    (f b : A → ℂ) (X : ℂ) :
    gjIntegral C ν (traceFourier C μ ψ f) (fun y => b y⁻¹) ((qv : ℂ)⁻¹ * X⁻¹) =
      ∫ y, dualIntegrand C μ ψ f b X y ∂μ := by
  rw [gj_direct C μ norm ν h]
  congr 1
  funext y
  have eq : r⁻¹ ^ 3 * ((qv : ℂ)⁻¹ * X⁻¹)⁻¹ = r⁻¹ * X := by
    rw [← sqrt_card_square (v := v),mul_inv_rev,inv_inv,inv_inv]
    by_cases he : r = 0
    · simp [he]
    field_simp
  simp only [directIntegrand,dualIntegrand,eq]

end
end ACSP.OddDivision
