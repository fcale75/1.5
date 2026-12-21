import ACSP.PrincipalCoefficientAverage
import ACSP.DivisionZetaTail

/-! # Vanishing of the shell integral when the test is invariant under principal units -/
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

open ClassSet Picard Weil Filter Topology
variable [IsUltrametricDist A] [ProperSpace A]
    (norm : ∀ x, ‖x‖ = C.absolute x)
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {τ : Aˣ →* E ≃ₗ[ℂ] E} (sm : Smooth τ)
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (large : 2 < Module.finrank ℂ E)
variable [MeasurableSpace Aˣ] [BorelSpace Aˣ] (ν : Measure Aˣ) [ν.IsHaarMeasure]

omit [StarRing A] [IsUltrametricDist A] [ProperSpace A] [FiniteDimensional ℂ E] in
theorem translate_average {B : Type} [Fintype B] [Nonempty B] (a : B → Aˣ)
    {g : Aˣ → ℂ} (hi : Integrable g ν) (zero : ∀ x, ∑ i, g (a i * x) = 0) :
    ∫ x, g x ∂ν = 0 := by
  have h (i : B) : Integrable (fun x => g (a i * x)) ν :=
    (measurePreserving_mul_left ν (a i)).integrable_comp_of_integrable hi
  have e : (∑ i, ∫ x, g (a i * x) ∂ν) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => h i)]
    simp only [zero,integral_zero]
  simp only [integral_mul_left_eq_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

include sm in
omit [MeasurableSpace Aˣ] [BorelSpace Aˣ] [StarRing A] [IsUltrametricDist A] [ProperSpace A] [FiniteDimensional ℂ E] in
theorem coefficient_lc (x : E) (p : E →ₗ[ℂ] ℂ) (dual : Bool) :
    IsLocallyConstant (zetaCoefficient τ x p dual) := by
  cases dual
  · exact (sm x).comp p
  exact ((sm x).comp_continuous continuous_inv).comp p

include norm sm irr large in
theorem shell_average (x : E) (p : E →ₗ[ℂ] ℂ) (dual : Bool)
    {f : A → ℂ} (lc : IsLocallyConstant f) (n : ℤ)
    (stable : ∀ g ∈ zetaShell C n, ∀ u ∈ principalSubgroup A, f (u*g).val = f g.val) :
    (∫ g in zetaShell C n, f g.val * zetaCoefficient τ x p dual g ∂ν) = 0 := by
  let H := (principalSubgroup A).map τ
  have : Finite H := finite_principal_image sm
  let _ := Fintype.ofFinite H
  choose a ha ea using (fun i : H => show ∃ u ∈ principalSubgroup A, τ u = i.val from i.property)
  have cp := zetaShell_compact C norm n
  rw [← integral_indicator cp.measurableSet]
  apply translate_average ν a
  · apply IntegrableOn.integrable_indicator
    · exact (lc.continuous.comp Units.continuous_val |>.mul
        (coefficient_lc sm x p dual).continuous).continuousOn.integrableOn_compact cp
    exact cp.measurableSet
  intro g
  by_cases hg : g ∈ zetaShell C n
  · have mem (i) := (principal_shell C norm _ (ha i) g n).mpr hg
    simp only [Set.indicator_of_mem (mem _),stable g hg _ (ha _)]
    rw [← Finset.mul_sum,coefficient_sum_zero C norm irr large x p dual a ea g,mul_zero]
  have out (i) := mt (principal_shell C norm _ (ha i) g n).mp hg
  simp only [Set.indicator_of_notMem (out _),Finset.sum_const_zero]

end
end ACSP.OddDivision
