import ACSP.DivisionHaarEquation
import ACSP.DivisionFourierConductor
import Mathlib.MeasureTheory.Group.Integral

/-! # The dual local integral has only finitely many nonzero shells -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open Filter Topology WithZero
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F

omit [StarRing A] in
theorem uniform_test_period {g : A → ℂ} (lc : IsLocallyConstant g) (cp : HasCompactSupport g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : A, ‖a‖ < δ → ∀ x, g (a+x) = g x := by
  let f := fun p : A × A => g (p.1+p.2) - g p.2
  have c : IsLocallyConstant f :=
    (lc.comp_continuous (continuous_fst.add continuous_snd)).sub (lc.comp_continuous continuous_snd)
  have sub : ({0} : Set A) ×ˢ tsupport g ⊆ {p | f p = 0} := by
    rintro ⟨a,x⟩ ⟨(rfl : a = 0),_⟩
    simp [f]
  obtain ⟨U,W,op,_,mem,le,h⟩ := generalized_tube_lemma isCompact_singleton cp.isCompact
    (c.isOpen_fiber 0) sub
  obtain ⟨δ,pos,b⟩ := Metric.isOpen_iff.mp op _ (mem (Set.mem_singleton _))
  have eq (a : A) (ha : ‖a‖ < δ) (x : A) (nx : g x ≠ 0) : g (a+x) = g x :=
    sub_eq_zero.mp (h (show (a,x) ∈ U ×ˢ W from
      ⟨b (by simpa only [Metric.mem_ball,dist_zero_right] using ha),le (subset_tsupport g nx)⟩))
  refine ⟨δ,pos,fun a ha x => ?_⟩
  by_cases n : g x = 0
  · by_cases m : g (a+x) = 0
    · exact m.trans n.symm
    simpa using (eq (-a) (by rwa [norm_neg]) (a+x) m).symm
  exact eq a ha x n

variable [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]
    {ψ : v.adicCompletion F →+ Additive ℂˣ} {f b : A → ℂ}

theorem traceFourier_shift {a y : A} (per : ∀ x, f (a+x) = f x)
    (move : traceCharacter C ψ (a*y) ≠ 0) : traceFourier C μ ψ f y = 0 := by
  let u := (traceCharacter C ψ (a*y)).toMul.val
  have e : (fun x => f (a+x) * phase C ψ (a+x) y) = fun x => u * (f x * phase C ψ x y) := by
    funext x
    rw [per,mul_left_comm]
    change f x * (traceCharacter C ψ ((a+x)*y)).toMul.val =
      f x * (u * (traceCharacter C ψ (x*y)).toMul.val)
    rw [add_mul,map_add]
    rfl
  have h := integral_add_left_eq_self (μ := μ) (fun x => f x * phase C ψ x y) a
  rw [e,integral_const_mul] at h
  by_contra nz
  have one : u = 1 := mul_right_cancel₀ nz (h.trans (one_mul _).symm)
  exact move (congrArg Additive.ofMul (show (traceCharacter C ψ (a*y)).toMul = 1 from Units.ext one))

variable (norm : ∀ x, ‖x‖ = C.absolute x)
include norm in
omit [MeasurableSpace A] [BorelSpace A] in
theorem shells_escape (r : ℝ) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ y : shell C j, r < ‖y.val‖ := by
  obtain ⟨u,hu⟩ := NormedField.exists_lt_norm Kᵥ (max r 0)
  let x := algebraMap Kᵥ A u
  have hx : ‖x‖ = ‖u‖ := (norm x).trans (C.absolute_scalar u)
  have nz : Valued.v (C.nrd x) ≠ 0 := Valued.v.ne_zero_iff.mpr
    (mt (C.nrd_eq_zero _).mp (norm_pos_iff.mp (hx.symm ▸ (max_lt_iff.mp hu).2)))
  let n := WithZero.log (Valued.v (C.nrd x))
  refine ⟨n.toNat + 1,fun j hj y => lt_trans ((max_lt_iff.mp hu).1.trans_eq hx.symm) ?_⟩
  rw [← reduced_lt C norm,y.property,← WithZero.exp_log nz,WithZero.exp_lt_exp]
  change n < (j : ℤ)
  omega

include norm in
theorem traceFourier_high (nt : ∃ z, traceCharacter C ψ z ≠ 0) (test : principalTest μ f) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ y : shell C j, traceFourier C μ ψ f y.val = 0 := by
  obtain ⟨z,nz⟩ := nt
  obtain ⟨δ,pos,h⟩ := uniform_test_period test.1 test.2.1
  obtain ⟨N,bound⟩ := shells_escape C norm (‖z‖ / δ)
  refine ⟨N,fun j hj y => ?_⟩
  have lt := bound j hj y
  have py := lt_of_le_of_lt (div_nonneg (norm_nonneg _) pos.le) lt
  apply traceFourier_shift C μ (a := z * y.val⁻¹)
  · apply h
    rw [norm_mul,norm_inv,← div_eq_mul_inv,div_lt_iff₀ py,mul_comm]
    exact (div_lt_iff₀ pos).mp lt
  rwa [inv_mul_cancel_right₀ (norm_pos_iff.mp py)]

local notation "Oᵥ" => v.adicCompletionIntegers F

/-- The functional equation as a sum over all dual shells, with no
cutoff depending on the test function supplied by the comparison. -/
def localEquation (b : A → ℂ) (a m : ℕ) : Prop :=
  ∃ (ψ : Kᵥ →+ Additive ℂˣ) (P Q : Polynomial ℂ) (ε : ℂ) (w : ℕ → ℂ),
    (∀ z ∈ Oᵥ, ψ z = 0) ∧ (∃ z, traceCharacter C ψ z ≠ 0) ∧
    P.coeff 0 = 1 ∧ Q.natDegree ≤ m ∧ ε ≠ 0 ∧
    ∀ f, principalTest μ f →
      {z : ℂ | z ≠ 0 ∧ Q.eval z⁻¹ * (∑' j : ℕ, w j * dualShell C μ ψ f b j * z^j) =
        z^a * P.eval z * (ε * ∫ x, f x * b x ∂μ)}.Infinite

include norm in
theorem localEquation.finite {a m : ℕ} (fe : localEquation C μ b a m) :
    haarEquation C μ b a m := by
  obtain ⟨ψ,P,Q,ε,w,triv,nt,hp,hq,nz,h⟩ := fe
  refine ⟨ψ,P,Q,ε,w,triv,hp,hq,nz,fun f test => ?_⟩
  obtain ⟨N,high⟩ := traceFourier_high C μ norm nt test
  have zero (j : ℕ) (hj : N ≤ j) : dualShell C μ ψ f b j = 0 := by
    unfold dualShell
    have e : (shell C j).indicator (fun z => traceFourier C μ ψ f z * b z⁻¹) = 0 := by
      funext y
      by_cases hy : y ∈ shell C j
      · rw [Set.indicator_of_mem hy,high j hj ⟨y,hy⟩,zero_mul]
        rfl
      exact Set.indicator_of_notMem hy _
    rw [e]
    exact integral_zero _ _
  refine ⟨N,(h f test).mono ?_⟩
  rintro z ⟨ne,eq⟩
  refine ⟨ne,?_⟩
  rw [← eq]
  congr 1
  rw [tsum_eq_sum (s := Finset.range N)]
  · simp only [dualPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  intro j hj
  rw [zero j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))),mul_zero,zero_mul]

end
end ACSP.OddDivision
