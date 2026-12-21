import ACSP.CompactFourierShell
import ACSP.LocalEulerClear

/-! # The local zeta equation on test functions in the units

Use finite linear combinations of equal small balls with total mass zero.
On the Fourier side the transform of the ball about zero and the fixed
normalizing constants can be included in the linear functional on each
shell. Only values on locally constant functions enter the equation. -/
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

def zetaSum (ψ : Kᵥ →+ Additive kˣ) (N : ℕ)
    (T : ∀ j, (shell C j → k) →ₗ[k] k) (u : Aˣ) : Polynomial k :=
  ∑ j ∈ Finset.range N, Polynomial.C
    (T j (fun y => phase C ψ u.val y.val - phase C ψ 1 y.val)) * X^j

theorem zetaSum_fourier [ProperSpace A] (norm : ∀ x, ‖x‖ = C.absolute x)
    (ψ : Kᵥ →+ Additive kˣ) (triv : ∀ t ∈ Oᵥ, ψ t = 0) (N : ℕ)
    (T : ∀ j, (shell C j → k) →ₗ[k] k) :
    FourierExpansion C ψ (zetaSum C ψ N T) := by
  classical
  intro j
  by_cases hj : j ∈ Finset.range N
  · obtain ⟨n,x,w,h⟩ := finite_fourier C norm j ψ triv (T j)
    refine ⟨n,x,w,fun u hu => ?_⟩
    rw [zetaSum,finsetSum_coeff,Finset.sum_eq_single_of_mem j hj]
    · simpa only [coeff_C_mul_X_pow,ite_true] using h u hu
    intro i _ ne
    simp [Ne.symm ne]
  refine ⟨0,Fin.elim0,Fin.elim0,fun u _ => ?_⟩
  rw [zetaSum,finsetSum_coeff,Fintype.sum_empty]
  apply Finset.sum_eq_zero
  intro i hi
  have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
  simp [ne]

/-- The inverse local Euler polynomials are P(X) and Q(1/X), with
the residue cardinality absorbed into Q. The functional equation is
needed for infinitely many unramified twists of each test function. -/
def ZetaEquation (m s : ℕ) (b : Aˣ → k) : Prop :=
  ∃ (ψ : Kᵥ →+ Additive kˣ) (N : ℕ) (T : ∀ j, (shell C j → k) →ₗ[k] k)
    (P Q : Polynomial k), (∀ t ∈ Oᵥ, ψ t = 0) ∧ P.coeff 0 = 1 ∧ Q.natDegree ≤ m ∧
    ∀ (n : ℕ) (u : Fin n → Aˣ) (w : Fin n → k),
      (∀ i, localUnit C (u i)) → (∑ i, w i) = 0 →
      {z : k | z ≠ 0 ∧ Q.eval z⁻¹ * (∑ j ∈ Finset.range N,
        T j (fun y => ∑ i, w i * phase C ψ (u i).val y.val) * z^j) =
        z^(2-m+s) * P.eval z * (∑ i, w i * b (u i))}.Infinite

theorem ZetaEquation.unit [ProperSpace A] (norm : ∀ x, ‖x‖ = C.absolute x)
    {m s : ℕ} (dim : m ≤ 2) {b : Aˣ → k} (h : ZetaEquation C m s b) :
    UnitEquation C s b := by
  obtain ⟨ψ,N,T,P,Q,triv,constant,degree,fe⟩ := h
  refine ⟨ψ,zetaSum C ψ N T,P,reflect m Q,triv,zetaSum_fourier C norm ψ triv N T,
    constant,fun u hu => clear_euler dim degree ?_⟩
  have one : localUnit C 1 := by simp [localUnit,nrd]
  have eq := fe 2 ![u,1] ![1,-1] (by intro i; fin_cases i; exact hu; exact one)
    (by simp [Fin.sum_univ_two])
  simp only [zetaSum,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  simpa [Fin.sum_univ_two,sub_eq_add_neg] using eq

end
end ACSP.OddDivision
