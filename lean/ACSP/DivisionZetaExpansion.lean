import ACSP.DivisionEulerPolynomial

/-! # Evaluating the shell series in the local functional equation -/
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

omit [MeasurableSpace Aˣ] [BorelSpace Aˣ] [StarRing A] [IsUltrametricDist A] [ProperSpace A] in
theorem test_support_units {f : A → ℂ} (test : regularTest f) :
    IsCompact (Function.support fun u : Aˣ => f u.val) := by
  have eq : Units.val '' (Function.support fun u : Aˣ => f u.val) = Function.support f := by
    ext x
    constructor
    · rintro ⟨u,h,rfl⟩
      exact h
    intro h
    have nx : x ≠ 0 := by rintro rfl; exact h test.2.2
    exact ⟨Units.mk0 x nx,h,rfl⟩
  rw [Units.isEmbedding_val₀.isCompact_iff,eq]
  have closed : IsClosed (Function.support f) := (test.1.isOpen_fiber 0).isClosed_compl
  exact test.2.1.isCompact.of_isClosed_subset closed (subset_tsupport f)

include norm sm in
omit [FiniteDimensional ℂ E] [ProperSpace A] in
theorem gjIntegral_series (dual : Bool) (x : E) (p : E →ₗ[ℂ] ℂ)
    {f b : A → ℂ} (test : regularTest f) (hb : ∀ u : Aˣ, b u.val = zetaCoefficient τ x p dual u)
    (X : ℂ) :
    gjIntegral C ν f b X = ∑' n : ℤ, zetaSeries C ν τ dual x p f n * X^n := by
  let H := fun u : Aˣ => f u.val * zetaCoefficient τ x p dual u *
    (((Real.sqrt qv : ℂ) * X⁻¹)^normIndex C u.val)
  have lc : IsLocallyConstant H :=
    ((test.1.comp_continuous Units.continuous_val).mul (coefficient_lc sm x p dual)).mul
      (by simpa only [Function.comp_def,neg_neg] using
        (index_lc C norm).comp (fun j : ℤ => ((Real.sqrt qv : ℂ) * X⁻¹)^(-j)))
  have hi : Integrable H ν := by
    apply lc.continuous.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (test_support_units test)
    intro u hu e
    exact hu (by simp [H,show f u.val = 0 from e])
  have dis : Pairwise (fun m n => Disjoint (zetaShell C m) (zetaShell C n)) := by
    intro m n ne
    apply Set.disjoint_left.mpr
    intro u hm hn
    exact ne ((show -normIndex C u.val = m from hm).symm.trans hn)
  have meas (n) : MeasurableSet (zetaShell C n) := ((index_lc C norm).isOpen_fiber n).measurableSet
  have eq : (⋃ n, zetaShell C n) = Set.univ :=
    Set.eq_univ_of_forall fun u => Set.mem_iUnion.mpr ⟨_,rfl⟩
  have split := integral_iUnion meas dis (hi.integrableOn (s := ⋃ n, zetaShell C n))
  rw [eq,setIntegral_univ] at split
  simp only [gjIntegral,hb]
  change (∫ u, H u ∂ν) = _
  rw [split]
  apply tsum_congr
  intro n
  have e : Set.EqOn H (fun u => f u.val * zetaCoefficient τ x p dual u *
      (((Real.sqrt qv : ℂ) * X⁻¹)^(-n))) (zetaShell C n) := by
    intro u h
    have hn : -normIndex C u.val = n := h
    simp only [H,← hn,neg_neg]
  rw [setIntegral_congr_fun (meas n) e,integral_mul_const,mul_zpow,inv_zpow,
    zpow_neg X,inv_inv,zetaSeries]
  ring

end
end ACSP.OddDivision
