import ACSP.HurwitzIntegralGroup
import ACSP.SecondSplitting
import ACSP.FourSquares
import ACSP.CompletionComparison

/-! # The diagonal Hamilton plane and the primes of Q -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
open ACSP.Arithmetic ACSP.Arithmetic.FiniteIsometries Auxiliary
open scoped Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

def hamilton : QuaternionModel ℚ Q := ⟨-1,-1,AlgEquiv.refl,fun _ => rfl⟩

def signature : Fin 3 → ℚˣ := ![-1,1,1]

theorem hamilton_definite : hamilton.definite := by
  intro f
  change f (-1) < 0 ∧ f (-1) < 0
  simp

theorem hamilton_norms : hamilton.NormTheorem := hamilton_norm rfl rfl

variable (v : HeightOneSpectrum (𝓞 ℚ))

theorem unit_signature {K : Type} [Field K] (f : ℚ →+* K) (O : Subring K) (m : Fin 3) :
    (localDiagonal signature f m).val ∈ O ∧ (localDiagonal signature f m).inv ∈ O := by
  have e : signature m = 1 ∨ signature m = -1 := by fin_cases m <;> decide
  unfold localDiagonal
  rcases e with e | e
  · rw [e,map_one]
    exact ⟨one_mem _,one_mem _⟩
  rw [e]
  have t : Units.map f.toMonoidHom (-1 : ℚˣ) = -1 := by
    apply Units.ext
    change f (-1) = -1
    rw [map_neg,map_one]
  rw [t]
  exact ⟨neg_mem (one_mem _),neg_mem (one_mem _)⟩

theorem good_signature : goodDiagonal signature v :=
  unit_signature _ (v.adicCompletionIntegers ℚ).toSubring

theorem hamilton_integral (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal) :
    Nonempty (HamiltonSplit.Integral hamilton v) :=
  HamiltonSplit.exists_integral hamilton v rfl rfl odd

variable (p : ℕ) [Fact p.Prime]

def primeAt : HeightOneSpectrum (𝓞 ℚ) :=
  EmbeddingPrime.place (algebraMap ℚ ℚ_[p])

theorem primeAt_over : (p : 𝓞 ℚ) ∈ (primeAt p).asIdeal :=
  EmbeddingPrime.over (algebraMap ℚ ℚ_[p])

theorem primeAt_odd (large : 2 < p) : (2 : 𝓞 ℚ) ∉ (primeAt p).asIdeal := by
  intro h
  have dvd := (EmbeddingPrime.nat_mem (algebraMap ℚ ℚ_[p]) 2).mp
    (by rw [Nat.cast_ofNat]; exact h)
  exact (not_le_of_gt large) (Nat.le_of_dvd (by decide) dvd)

theorem primeAt_field :
    ∃ e : ℚ_[p] ≃+* (primeAt p).adicCompletion ℚ, Continuous e ∧ Continuous e.symm := by
  obtain ⟨e,ct,ct',_⟩ := PrimeTopology.padic (algebraMap ℚ ℚ_[p])
  exact ⟨e.symm,ct',ct⟩

end
end ACSP.Hurwitz.Arithmetic
