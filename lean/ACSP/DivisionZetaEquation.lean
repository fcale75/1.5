import ACSP.DualIntegralConvergence

/-! # The local functional equation with additive Haar measure -/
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

/-- The factor |nrd x|^(s-3/2) in additive measure, with X = q^(-s). -/
def directIntegrand (f b : A → ℂ) (X : ℂ) (x : A) : ℂ :=
  f x * b x * (((Real.sqrt v.asIdeal.absNorm : ℂ)⁻¹ ^ 3 * X⁻¹) ^ log (Valued.v (C.nrd x)))

include norm in
omit [BorelSpace A] in
theorem direct_integral [IsUltrametricDist A] (test : principalTest μ f) (X : ℂ) :
    (∫ x, directIntegrand C f b X x ∂μ) = ∫ x, f x * b x ∂μ := by
  have eq : directIntegrand C f b X = fun x => f x * b x := by
    funext x
    by_cases h : f x = 0
    · simp [directIntegrand,h]
    have sm := test.2.2.1 (show x ∈ Function.support f from h)
    rw [Metric.mem_ball,dist_eq_norm] at sm
    have near : ‖x-1‖ < ‖(1:A)‖ := by rwa [norm_one]
    have unit := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm near.ne
    rw [sub_add_cancel,max_eq_right near.le] at unit
    have val : Valued.v (C.nrd x) = Valued.v (C.nrd 1) := by
      apply le_antisymm <;> rw [← not_lt,reduced_lt C norm,unit] <;> exact lt_irrefl _
    rw [directIntegrand,val,show C.nrd 1 = 1 by simp [nrd],map_one,log_one,zpow_zero,mul_one]
  rw [eq]

/-- P and Q are the reciprocal Euler polynomials at s and 1-s.
Only mean-zero tests on the first principal units are needed. -/
def integralEquation (b : A → ℂ) (a m : ℕ) : Prop :=
  ∃ (ψ : Kᵥ →+ Additive ℂˣ) (P Q : Polynomial ℂ) (ε : ℂ),
    (∀ z ∈ Oᵥ, ψ z = 0) ∧ (∃ z, traceCharacter C ψ z ≠ 0) ∧
    P.coeff 0 = 1 ∧ Q.natDegree ≤ m ∧ ε ≠ 0 ∧
    ∀ f, principalTest μ f →
      {z : ℂ | z ≠ 0 ∧
        Q.eval ((v.asIdeal.absNorm : ℂ)⁻¹ * z⁻¹) * (∫ y, dualIntegrand C μ ψ f b z y ∂μ) =
        z^a * P.eval z * (ε * ∫ x, directIntegrand C f b z x ∂μ)}.Infinite

include norm in
theorem integralEquation.expand [IsUltrametricDist A] [ProperSpace A] [μ.IsAddHaarMeasure] {a m : ℕ}
    (lc : IsLocallyConstant (fun u : Aˣ => b u.val))
    (fe : integralEquation C μ b a m) : localEquation C μ b a m := by
  obtain ⟨ψ,P,Q,ε,triv,nt,hp,hq,nz,h⟩ := fe
  let R := Polynomial.C (v.asIdeal.absNorm : ℂ)⁻¹ * Polynomial.X
  have dr : R.natDegree ≤ 1 := by
    unfold R
    exact Polynomial.natDegree_mul_le.trans (by simp)
  have deg : (Q.comp R).natDegree ≤ m := by
    rw [Polynomial.natDegree_comp]
    exact (Nat.mul_le_mul hq dr).trans_eq (Nat.mul_one _)
  refine ⟨ψ,P,Q.comp R,ε,fun j => (Real.sqrt v.asIdeal.absNorm : ℂ)⁻¹ ^ j,
    triv,nt,hp,deg,nz,fun f test => (h f test).mono ?_⟩
  rintro z ⟨ne,eq⟩
  have hi := dualIntegrand_integrable C μ norm triv nt test lc z
  refine ⟨ne,?_⟩
  rw [dual_integral C μ norm triv test z hi,direct_integral C μ norm test] at eq
  rw [Polynomial.eval_comp,show R.eval z⁻¹ = (v.asIdeal.absNorm : ℂ)⁻¹ * z⁻¹ by simp [R]]
  exact eq

end
end ACSP.OddDivision
