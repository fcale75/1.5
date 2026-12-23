import ACSP.HurwitzReductionKernels

/-! # The rational prime is the uniformizer, and its norm is p -/
namespace ACSP.Hurwitz.Arithmetic
open NumberField IsDedekindDomain HeightOneSpectrum Module
open LevelSpace Words Sp Sp.Parameter.Depth
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology

variable (p : ℕ) [Fact p.Prime]
local notation "v₀" => primeAt p
local notation "K₀" => HeightOneSpectrum.adicCompletion ℚ (v₀)
local notation "O₀" => HeightOneSpectrum.adicCompletionIntegers ℚ (v₀)

omit [Fact p.Prime] in
theorem rational_norm : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,Module.finrank_self,pow_one]

theorem primeAt_ideal : (v₀).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  have hp : Irreducible (Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)})) := by
    rw [rational_norm,Nat.irreducible_iff_prime]
    rw [← Nat.prime_iff]
    exact Fact.out
  have h := Ideal.isPrime_of_irreducible_absNorm hp
  have nz : Ideal.span {(p : 𝓞 ℚ)} ≠ ⊥ := by simp [(Fact.out : p.Prime).ne_zero]
  exact ((h.isMaximal nz).eq_of_le (v₀).isPrime.ne_top
    (by rw [Ideal.span_singleton_le_iff_mem]; exact primeAt_over p)).symm

theorem primeAt_norm : Ideal.absNorm (v₀).asIdeal = p := by
  rw [primeAt_ideal,rational_norm]

def primeUnit : (K₀)ˣ := Units.mk0 (p : K₀) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

theorem primeUnit_value : Valued.v (primeUnit p).val = WithZero.exp (-1 : ℤ) := by
  have nz : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h := LocalHamilton.valued_integer (v₀) (p : 𝓞 ℚ)
  rw [map_natCast,(v₀).intValuation_eq_exp_neg_multiplicity nz,← primeAt_ideal,
    multiplicity_self (FiniteMultiplicity.of_prime_left (v₀).prime (v₀).prime.ne_zero),
    Nat.cast_one] at h
  exact h

end
end ACSP.Hurwitz.Arithmetic
