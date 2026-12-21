import ACSP.UnitZetaEquation
import ACSP.PrincipalAverage

/-! # The functional equation on the difference between a principal average and the identity

Only the tame case is used. A single test function suffices. Its
Fourier transform vanishes on the first three shells.
-/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A) {k : Type} [Field k]
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
open Polynomial

open ClassSet
variable {n : ℕ} {d : Fin n → Aˣ} {b : Aˣ → k}

def AverageEquation (d : Fin n → Aˣ) (b : Aˣ → k) : Prop :=
  ∃ (ψ : Kᵥ →+ Additive kˣ) (N : ℕ) (T : ∀ j, (shell C j → k) →ₗ[k] k)
    (P Q : Polynomial k) (m : ℕ),
    (∀ t ∈ Oᵥ, ψ t = 0) ∧ P.coeff 0 = 1 ∧ Q.natDegree ≤ m ∧ m ≤ 2 ∧
    {z : k | z ≠ 0 ∧ Q.eval z⁻¹ * (∑ j ∈ Finset.range N,
      T j (fun y => (∑ i, phase C ψ (d i).val y.val) - (n:k) * phase C ψ 1 y.val) * z^j) =
      z^(2-m) * P.eval z * ((∑ i, b (d i)) - (n:k) * b 1)}.Infinite

variable [IsUltrametricDist A] (norm : ∀ x, ‖x‖ = C.absolute x)

include norm in
theorem ZetaEquation.average {m : ℕ} (dim : m ≤ 2) (h : ZetaEquation C m 0 b)
    (units : ∀ i, d i ∈ principalUnits A) : AverageEquation C d b := by
  obtain ⟨ψ,N,T,P,Q,triv,constant,degree,fe⟩ := h
  refine ⟨ψ,N,T,P,Q,m,triv,constant,degree,dim,?_⟩
  have unit : ∀ i : Fin (n+1), localUnit C (Fin.cons (α := fun _ => Aˣ) 1 d i) := by
    intro i
    cases i using Fin.cases with
    | zero => simp [localUnit,nrd]
    | succ i =>
      rw [Fin.cons_succ]
      unfold localUnit
      rw [← Valued.toNormedField.norm_eq_one_iff,← Real.sq_sqrt (norm_nonneg _),
        ← absolute,← norm,small_unit (units i),one_pow]
  have e := fe (n+1) (Fin.cons (α := fun _ => Aˣ) 1 d) (Fin.cons (α := fun _ => k) (-(n:k)) (fun _ : Fin n => (1:k))) unit
    (by simp [Fin.sum_univ_succ])
  simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Units.val_one,one_mul,neg_mul,
    neg_add_eq_sub,Nat.add_zero] using e

omit [IsUltrametricDist A] in
include norm in
theorem AverageEquation.sum (h : AverageEquation C d b) (units : ∀ i, d i ∈ principalUnits A) :
    ∑ i, b (d i) = (n:k) * b 1 := by
  obtain ⟨ψ,N,T,P,Q,m,triv,constant,degree,dim,fe⟩ := h
  let a (j : ℕ) := T j (fun y => (∑ i, phase C ψ (d i).val y.val) - (n:k) * phase C ψ 1 y.val)
  have low (j : ℕ) (hj : j ≤ 2) : a j = 0 := by
    have e (i : Fin n) (y : shell C j) : phase C ψ (d i).val y.val = phase C ψ 1 y.val := by
      apply phase_eq C (s := 0) hj _ ψ triv y
      rw [Nat.cast_zero,neg_zero,WithZero.exp_zero,← Valued.toNormedField.norm_lt_one_iff,
        ← Real.sq_sqrt (norm_nonneg _),← absolute,← norm]
      exact pow_lt_one₀ (norm_nonneg _) (units i) (by decide)
    simp [a,e,nsmul_eq_mul]
    exact map_zero (T j)
  let Z := ∑ j ∈ Finset.range N, Polynomial.C (a j) * X^j
  have zero (j : ℕ) (hj : j ≤ 2) : Z.coeff j = 0 := by
    rw [show Z = _ from rfl,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    by_cases eq : j = i
    · subst i
      rw [low j hj,map_zero,zero_mul,coeff_zero]
    simp [eq]
  have e : reflect m Q * Z = (P * Polynomial.C ((∑ i, b (d i)) - (n:k) * b 1)) * X^(2+0) := by
    apply clear_euler (s := 0) dim degree
    simp only [Z,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact fe
  have z : (reflect m Q * Z).coeff 2 = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    rw [zero _ (by omega),mul_zero]
  rw [e,coeff_mul_X_pow'] at z
  simpa [constant,sub_eq_zero] using z

end
end ACSP.OddDivision
