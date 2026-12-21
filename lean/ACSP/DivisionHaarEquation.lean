import ACSP.PrincipalHaarTest
import ACSP.DivisionFourierShell
import ACSP.LocalEulerClear

/-! # A tame local functional equation forces constancy on principal units

Write X = q^(-s). The dual integral has a term of degree j from the
shell of reduced norm of valuation -j. On that shell both the change
from additive to multiplicative Haar measure and the remaining powers
of q are constants. These constants are included in the weights.
-/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open Polynomial
open scoped Classical
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A) [MeasurableSpace A] (μ : Measure A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F

def traceFourier (ψ : Kᵥ →+ Additive ℂˣ) (f : A → ℂ) (y : A) : ℂ :=
  ∫ x, f x * phase C ψ x y ∂μ

def dualShell (ψ : Kᵥ →+ Additive ℂˣ) (f b : A → ℂ) (j : ℕ) : ℂ :=
  ∫ y, (shell C j).indicator (fun z => traceFourier C μ ψ f z * b z⁻¹) y ∂μ

def dualPolynomial (ψ : Kᵥ →+ Additive ℂˣ) (f b : A → ℂ) (w : ℕ → ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range N, Polynomial.C (w j * dualShell C μ ψ f b j) * X^j

/-- The local functional equation restricted to mean-zero functions supported
in the principal units. The dual Euler factor has degree at most m, and the
epsilon exponent is a. In the tame case a = 2-m. -/
def haarEquation (b : A → ℂ) (a m : ℕ) : Prop :=
  ∃ (ψ : Kᵥ →+ Additive ℂˣ) (P Q : Polynomial ℂ) (ε : ℂ) (w : ℕ → ℂ),
    (∀ z ∈ Oᵥ, ψ z = 0) ∧ P.coeff 0 = 1 ∧ Q.natDegree ≤ m ∧ ε ≠ 0 ∧
    ∀ f, principalTest μ f → ∃ N : ℕ,
      {z : ℂ | z ≠ 0 ∧ Q.eval z⁻¹ * (dualPolynomial C μ ψ f b w N).eval z =
        z^a * P.eval z * (ε * ∫ x, f x * b x ∂μ)}.Infinite

variable (norm : ∀ x, ‖x‖ = C.absolute x)
    {ψ : v.adicCompletion F →+ Additive ℂˣ} {f b : A → ℂ}

include norm in
theorem traceFourier_low (triv : ∀ z ∈ Oᵥ, ψ z = 0) (test : principalTest μ f)
    {j : ℕ} (hj : j ≤ 2) (y : shell C j) : traceFourier C μ ψ f y.val = 0 := by
  have e : (fun x => f x * phase C ψ x y.val) = fun x => f x * phase C ψ 1 y.val := by
    funext x
    by_cases h : f x = 0
    · rw [h,zero_mul,zero_mul]
    have sm := test.2.2.1 (show x ∈ Function.support f from h)
    rw [Metric.mem_ball,dist_eq_norm] at sm
    apply congrArg (f x * ·)
    apply phase_eq C (s := 0) hj _ ψ triv y
    rw [Nat.cast_zero,neg_zero,WithZero.exp_zero,← Valued.toNormedField.norm_lt_one_iff,
      ← Real.sq_sqrt (norm_nonneg _),← absolute,← norm]
    exact pow_lt_one₀ (norm_nonneg _) sm (by decide)
  unfold traceFourier
  rw [e,integral_mul_const,test.2.2.2,zero_mul]

include norm in
theorem dual_low (triv : ∀ z ∈ Oᵥ, ψ z = 0) (test : principalTest μ f)
    (w : ℕ → ℂ) (N : ℕ) {j : ℕ} (hj : j ≤ 2) :
    (dualPolynomial C μ ψ f b w N).coeff j = 0 := by
  have zero : dualShell C μ ψ f b j = 0 := by
    unfold dualShell
    have e : (shell C j).indicator (fun z => traceFourier C μ ψ f z * b z⁻¹) = 0 := by
      funext y
      by_cases hy : y ∈ shell C j
      · rw [Set.indicator_of_mem hy,traceFourier_low C μ norm triv test hj ⟨y,hy⟩,zero_mul]
        rfl
      exact Set.indicator_of_notMem hy _
    rw [e]
    exact integral_zero _ _
  rw [dualPolynomial,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  by_cases eq : j = i
  · subst i
    simp [zero]
  rw [coeff_C_mul_X_pow,ite_eq_right eq]

variable {a m : ℕ}

include norm in
theorem haarEquation.integral_zero (h : haarEquation C μ b a m) (dim : m ≤ 2) (tame : a = 2-m) (test : principalTest μ f) :
    (∫ x, f x * b x ∂μ) = 0 := by
  subst a
  obtain ⟨ψ,P,Q,ε,w,triv,constant,degree,nz,fe⟩ := h
  obtain ⟨N,e⟩ := fe f test
  have eq := clear_euler (s := 0) dim degree e
  have low : (reflect m Q * dualPolynomial C μ ψ f b w N).coeff (2+0) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have le : ij.2 ≤ 2 := by
      rw [Finset.mem_antidiagonal] at hij
      omega
    rw [dual_low C μ norm triv test w N le,mul_zero]
  rw [eq,coeff_mul_X_pow'] at low
  simp only [le_refl, ↓reduceIte,Nat.sub_self,coeff_mul_C,constant,one_mul] at low
  exact (mul_eq_zero.mp low).resolve_left nz

include norm in
theorem haarEquation.constant [BorelSpace A] [μ.IsAddHaarMeasure] [ProperSpace A]
    [IsUltrametricDist A] (h : haarEquation C μ b a m) (dim : m ≤ 2) (tame : a = 2-m)
    (lc : IsLocallyConstant (fun u : Aˣ => b u.val))
    (u : Aˣ) (hu : u ∈ ClassSet.principalUnits A) : b u.val = b 1 := by
  obtain ⟨f,test,e⟩ := test_difference μ lc u hu
  exact sub_eq_zero.mp (e.symm.trans (h.integral_zero C μ norm dim tame test))

end
end ACSP.OddDivision
