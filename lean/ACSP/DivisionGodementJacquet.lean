import ACSP.DivisionRegularTests

/-! # The normalized local functional equation on regular tests

The external identity concerns only pairs f, Fourier(f) supported on
the group. Its epsilon constant is evaluated at the central point. -/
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
    (ψ : v.adicCompletion F →+ Additive ℂˣ)

omit [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
theorem primitive_trace_nonzero (prim : PrimitiveLocal (v := v) ψ) :
    ∃ z, traceCharacter C ψ z ≠ 0 := by
  obtain ⟨a,_,nz⟩ := prim.2
  let z := algebraMap Kᵥ A (a/2)
  have t : reducedTrace C z = a := by
    apply (algebraMap Kᵥ A).injective
    rw [reducedTrace_scalar]
    unfold z
    rw [C.star_scalar,← map_add]
    congr 1
    ring
  refine ⟨z,?_⟩
  change ψ (reducedTrace C z) ≠ 0
  rwa [t]

def gjEquation (b : A → ℂ) (D : InertialData (v.adicCompletion F)) : Prop :=
  ∃ (P Q : Polynomial ℂ) (ε : ℂ), LocalFactors.realizes D P Q ∧ ε ≠ 0 ∧
    ∀ f : A → ℂ, regularTest f → regularTest (traceFourier C μ ψ f) →
      ∀ X : ℂ, X ≠ 0 →
        Q.eval ((qv : ℂ)⁻¹ * X⁻¹) *
          gjIntegral C ν (traceFourier C μ ψ f) (fun y => b y⁻¹) ((qv : ℂ)⁻¹ * X⁻¹) =
          ε * (r * X)^D.conductor * P.eval X * gjIntegral C ν f b X

include norm in
theorem gjEquation.parameter [ProperSpace A] [IsUltrametricDist A] [μ.IsAddHaarMeasure]
    (measure : zetaNormalization C μ ν) (prim : PrimitiveLocal (v := v) ψ)
    {b : A → ℂ} {D : InertialData (v.adicCompletion F)}
    (fe : gjEquation C μ ν ψ b D) : parameterEquation C μ b D := by
  obtain ⟨P,Q,ε,fac,nz,eq⟩ := fe
  have nt := primitive_trace_nonzero C ψ prim
  have nn : r ≠ 0 := by
    have ne : (qv : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
    rw [← sqrt_card_square (v := v)] at ne
    exact fun h => ne (by rw [h]; norm_num)
  refine ⟨ψ,P,Q,ε * r^D.conductor,fac,prim.1,nt,mul_ne_zero nz (pow_ne_zero _ nn),?_⟩
  intro f test
  apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
  intro X hx
  have ne : X ≠ 0 := hx
  have e := eq f (principalTest.regular μ test) (regular_fourier C μ norm prim.1 nt test) X ne
  rw [gj_dual C μ norm ν measure,gj_direct C μ norm ν measure,mul_pow] at e
  refine ⟨ne,e.trans ?_⟩
  ring

end
end ACSP.OddDivision
