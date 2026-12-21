import ACSP.DivisionFourierTail

/-! # Reduced norm shells in the local zeta integral -/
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

include norm in
theorem measurable_shell (j : ℕ) : MeasurableSet (shell C j) := by
  rcases (shell C j).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h]; exact MeasurableSet.empty
  have eq : shell C j = {y : A | ‖y‖ = ‖x‖} := by
    ext y
    change Valued.v (C.nrd y) = exp (j : ℤ) ↔ ‖y‖ = ‖x‖
    rw [← (show Valued.v (C.nrd x) = exp (j : ℤ) from hx)]
    simp only [le_antisymm_iff, ← not_lt, reduced_lt C norm]
  rw [eq]
  exact (isClosed_eq continuous_norm continuous_const).measurableSet

omit [MeasurableSpace A] [BorelSpace A] in
theorem disjoint_shells : Pairwise (fun i j => Disjoint (shell C i) (shell C j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro y hi hj
  apply ne
  exact_mod_cast (exp_inj.mp ((show Valued.v (C.nrd y) = exp (i : ℤ) from hi).symm.trans hj))

omit [MeasurableSpace A] [BorelSpace A] in
theorem below_shells (y : A) (hy : y ∉ ⋃ j : ℕ, shell C j) : Valued.v (C.nrd y) < 1 := by
  by_contra! h
  have nz := ne_of_gt (lt_of_lt_of_le zero_lt_one h)
  let j := log (Valued.v (C.nrd y))
  have e : Valued.v (C.nrd y) = exp j := (exp_log nz).symm
  rw [e,← exp_zero (M := ℤ),exp_le_exp] at h
  exact hy (Set.mem_iUnion.mpr ⟨j.toNat,by
    change Valued.v (C.nrd y) = exp (j.toNat : ℤ)
    rw [Int.toNat_of_nonneg h,e]⟩)

include norm in
omit [BorelSpace A] in
theorem traceFourier_below (triv : ∀ z ∈ Oᵥ, ψ z = 0) (test : principalTest μ f)
    (y : A) (hy : y ∉ ⋃ j : ℕ, shell C j) : traceFourier C μ ψ f y = 0 := by
  have e : (fun x => f x * phase C ψ x y) = fun x => f x * phase C ψ 1 y := by
    funext x
    by_cases h : f x = 0
    · rw [h,zero_mul,zero_mul]
    have sm := test.2.2.1 (show x ∈ Function.support f from h)
    rw [Metric.mem_ball,dist_eq_norm] at sm
    have small := (reduced_lt C norm (x-1) 1).mpr (by rwa [norm_one])
    rw [show C.nrd 1 = 1 by simp [nrd],map_one] at small
    have lt : Valued.v (C.nrd ((x-1)*y)) < exp (2 : ℤ) := by
      rw [C.nrd_mul,map_mul]
      have le := mul_le_mul_of_nonneg_right small.le (show 0 ≤ Valued.v (C.nrd y) from zero_le)
      rw [one_mul] at le
      apply lt_of_le_of_lt (le.trans (below_shells C y hy).le)
      rw [← exp_zero (M := ℤ),exp_lt_exp]
      decide
    have same := triv _ (reducedTrace_integral C _ lt)
    rw [sub_mul,reducedTrace_sub,map_sub,sub_eq_zero] at same
    unfold phase
    rw [same]
  unfold traceFourier
  rw [e,integral_mul_const,test.2.2.2,zero_mul]

end
end ACSP.OddDivision
