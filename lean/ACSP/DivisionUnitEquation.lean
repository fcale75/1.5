import ACSP.DivisionFourierShell
import Mathlib.Algebra.Polynomial.Coeff

/-! # The conductor bound from the local functional equation

Put X = q^(-s) in the local zeta integral. Use the difference of two
equal small balls in the units, centered at u and at 1. The direct integral
is a constant times the difference of the matrix coefficients. The dual
integral is a polynomial since the test function has integral zero and
its transform vanishes on the integral elements.

After clearing the Euler denominators, the power of X is the Artin conductor
plus the degree of the dual Euler polynomial, hence two plus the Swan conductor.
The nonzero constant is absorbed into the polynomial multiplying the dual integral. -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A) {k : Type} [Field k]
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
open Polynomial

def localUnit (u : Aˣ) : Prop := Valued.v (C.nrd u.val) = 1

/-- The Fourier expansion on each shell uses the same weights for all u. -/
def FourierExpansion (ψ : Kᵥ →+ Additive kˣ) (Z : Aˣ → Polynomial k) : Prop :=
  ∀ j : ℕ, ∃ (n : ℕ) (x : Fin n → shell C j) (w : Fin n → k),
    ∀ u : Aˣ, localUnit C u → (Z u).coeff j =
      ∑ i, w i * (phase C ψ u.val (x i).val - phase C ψ 1 (x i).val)

def UnitEquation (s : ℕ) (b : Aˣ → k) : Prop :=
  ∃ (ψ : Kᵥ →+ Additive kˣ) (Z : Aˣ → Polynomial k) (P Q : Polynomial k),
    (∀ t ∈ Oᵥ, ψ t = 0) ∧ FourierExpansion C ψ Z ∧ P.coeff 0 = 1 ∧
    ∀ u : Aˣ, localUnit C u →
      Q * Z u = (P * Polynomial.C (b u - b 1)) * X^(2+s)

theorem FourierExpansion.coeff_zero {ψ : Kᵥ →+ Additive kˣ} {Z : Aˣ → Polynomial k}
    (four : FourierExpansion C ψ Z) (triv : ∀ t ∈ Oᵥ, ψ t = 0)
    {s : ℕ} {u : Aˣ} (hu : localUnit C u)
    (small : Valued.v (C.nrd (u.val-1)) < WithZero.exp (-(s : ℤ)))
    (j : ℕ) (hj : j ≤ 2+s) : (Z u).coeff j = 0 := by
  obtain ⟨n,x,w,e⟩ := four j
  rw [e u hu]
  apply Finset.sum_eq_zero
  intro i _
  rw [phase_eq C hj small ψ triv (x i),sub_self,mul_zero]

theorem UnitEquation.fixed {s : ℕ} {b : Aˣ → k} (h : UnitEquation C s b)
    {u : Aˣ} (hu : localUnit C u)
    (small : Valued.v (C.nrd (u.val-1)) < WithZero.exp (-(s : ℤ))) :
    b u = b 1 := by
  obtain ⟨ψ,Z,P,Q,triv,four,constant,fe⟩ := h
  have zero : (Q * Z u).coeff (2+s) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have le : ij.2 ≤ 2+s := by
      rw [Finset.mem_antidiagonal] at hij
      omega
    rw [four.coeff_zero C triv hu small _ le,mul_zero]
  rw [fe u hu,coeff_mul_X_pow'] at zero
  simp only [le_refl, ↓reduceIte, Nat.sub_self,coeff_mul_C,constant,one_mul] at zero
  exact sub_eq_zero.mp zero

end
end ACSP.OddDivision
