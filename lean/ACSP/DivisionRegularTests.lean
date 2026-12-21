import ACSP.DivisionMultiplicativeZeta

/-! # Both functions in the functional equation are supported on Dˣ

For a locally constant function, vanishing at zero is equivalent to
vanishing in a neighbourhood of zero. -/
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

def regularTest (f : A → ℂ) : Prop :=
  IsLocallyConstant f ∧ HasCompactSupport f ∧ f 0 = 0

variable [IsUltrametricDist A] {f : A → ℂ} {ψ : v.adicCompletion F →+ Additive ℂˣ}

omit [StarRing A] [BorelSpace A] [IsUltrametricDist A] in
theorem principalTest.regular (test : principalTest μ f) : regularTest f := by
  refine ⟨test.1,test.2.1,?_⟩
  by_contra ne
  have sm := test.2.2.1 (show (0:A) ∈ Function.support f from ne)
  simp [Metric.mem_ball,dist_eq_norm] at sm

include norm in
theorem regular_fourier [ProperSpace A] [μ.IsAddHaarMeasure]
    (triv : ∀ z ∈ Oᵥ, ψ z = 0) (nt : ∃ z, traceCharacter C ψ z ≠ 0)
    (test : principalTest μ f) : regularTest (traceFourier C μ ψ f) := by
  obtain ⟨N,high⟩ := traceFourier_high C μ norm nt test
  have cp : IsCompact (⋃ j ∈ Finset.range N, shell C j) :=
    (Finset.range N).finite_toSet.isCompact_biUnion (fun j _ => compact_shell C norm j)
  refine ⟨traceFourier_lc C μ norm triv test,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact cp
    intro y hy
    have nz : traceFourier C μ ψ f y ≠ 0 := hy
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (of_not_not (mt (traceFourier_below C μ norm triv test y) nz))
    have small : j < N := lt_of_not_ge fun h => nz (high j h ⟨y,hj⟩)
    exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr small,hj⟩
  apply traceFourier_below C μ norm triv test
  intro h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  change Valued.v (C.nrd 0) = exp (j : ℤ) at hj
  rw [(C.nrd_eq_zero _).mpr rfl,map_zero] at hj
  exact exp_ne_zero hj.symm

end
end ACSP.OddDivision
