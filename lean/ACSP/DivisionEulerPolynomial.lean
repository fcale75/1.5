import ACSP.DivisionZetaAverage
import Mathlib.Algebra.Polynomial.Degree.Units

/-! # The Euler polynomial of a large irreducible representation of Dˣ

Use X = q^(-s). The coefficient of X^n comes from the shell of reduced
norm valuation n. A common denominator clears every test integral to a
Laurent polynomial. The normalized least such denominator is 1, both
for the representation and for its dual. -/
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

def zetaSeries (τ : Aˣ →* E ≃ₗ[ℂ] E) (dual : Bool) (x : E)
    (p : E →ₗ[ℂ] ℂ) (f : A → ℂ) (n : ℤ) : ℂ :=
  (Real.sqrt qv : ℂ)^(-n) *
    ∫ u in zetaShell C n, f u.val * zetaCoefficient τ x p dual u ∂ν

include norm sm irr large in
theorem zetaSeries_finite (dual : Bool) (x : E) (p : E →ₗ[ℂ] ℂ)
    {f : A → ℂ} (lc : IsLocallyConstant f) (cp : HasCompactSupport f) :
    (Function.support (zetaSeries C ν τ dual x p f)).Finite := by
  obtain ⟨J,fin,h⟩ := exceptional_shells C norm lc cp
  apply fin.subset
  intro n hn
  by_contra no
  apply hn
  rw [zetaSeries,shell_average C norm sm irr large ν x p dual lc n (h n no),mul_zero]

def seriesProduct (P : Polynomial ℂ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ i ∈ P.support, P.coeff i * a (n-i)

theorem seriesProduct_one (a : ℤ → ℂ) : seriesProduct 1 a = a := by
  funext n
  rw [seriesProduct,Finset.sum_eq_single 0]
  · simp
  · intro i _ ne
    simp [Polynomial.coeff_one,ne]
  · simp [Polynomial.mem_support_iff]

def clearsZeta (τ : Aˣ →* E ≃ₗ[ℂ] E) (dual : Bool) (P : Polynomial ℂ) : Prop :=
  ∀ (x : E) (p : E →ₗ[ℂ] ℂ) (f : A → ℂ), IsLocallyConstant f → HasCompactSupport f →
    (Function.support (seriesProduct P (zetaSeries C ν τ dual x p f))).Finite

def eulerDenominator (τ : Aˣ →* E ≃ₗ[ℂ] E) (dual : Bool) (P : Polynomial ℂ) : Prop :=
  P.coeff 0 = 1 ∧ clearsZeta C ν τ dual P ∧
    ∀ Q : Polynomial ℂ, clearsZeta C ν τ dual Q → P ∣ Q

include norm sm irr large in
theorem eulerDenominator_iff (dual : Bool) (P : Polynomial ℂ) :
    eulerDenominator C ν τ dual P ↔ P = 1 := by
  have one : clearsZeta C ν τ dual 1 := by
    intro x p f lc cp
    rw [seriesProduct_one]
    exact zetaSeries_finite C norm sm irr large ν dual x p lc cp
  constructor
  · rintro ⟨h,_,least⟩
    have u := isUnit_of_dvd_one (least 1 one)
    obtain ⟨a,_,rfl⟩ := Polynomial.isUnit_iff.mp u
    simpa using congrArg Polynomial.C (show a = 1 by simpa using h)
  rintro rfl
  exact ⟨by simp,one,fun _ _ => one_dvd _⟩

end
end ACSP.OddDivision
