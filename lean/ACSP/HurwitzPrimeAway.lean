import ACSP.HurwitzPrincipalRows

/-! # Division by p in the local Hurwitz orders away from p -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
local notation "ι" => scalarMap v
open FiniteIsometries
local notation "F₀" => factors hamilton signature
local notation "L₀" => groups hamilton signature
local notation "δ₀" => diagonal hamilton signature
local notation "G₀" => Form.group (hamilton.hermitian signature)
open Words Levels Sp Sp.Parameter.Depth
local notation "v₂" => primeAt 2
variable (p : ℕ) [Fact p.Prime]

theorem prime_other (ne : v ≠ primeAt p) : (p : 𝓞 ℚ) ∉ v.asIdeal := by
  intro h
  apply ne
  symm
  apply HeightOneSpectrum.ext
  apply (primeAt p).isMaximal.eq_of_le v.isPrime.ne_top
  rwa [primeAt_ideal,Ideal.span_singleton_le_iff_mem]

theorem prime_unit_away (ne : v ≠ primeAt p) :
    ((p : Kᵥ)⁻¹) ∈ (Oᵥ).toSubring := by
  have h := (v.intValuation_eq_one_iff_mem_primeCompl (p : 𝓞 ℚ)).mpr (prime_other v p ne)
  rw [← LocalHamilton.valued_integer,map_natCast] at h
  change Valued.v (p : Kᵥ) = 1 at h
  change Valued.v (p : Kᵥ)⁻¹ ≤ 1
  rw [map_inv₀,h,inv_one]

theorem scale_order {a : Kᵥ} (ha : a ∈ (Oᵥ).toSubring)
    {x : Dᵥ} (hx : x ∈ completedOrder v) : a • x ∈ completedOrder v := by
  have h : algebraMap (Kᵥ) (Dᵥ) a ∈ completedOrder v := by
    change entries (Oᵥ).toSubring (algebraMap (Kᵥ) (Dᵥ) a)
    simpa [entries,Algebra.algebraMap_eq_smul_one] using ha
  rw [Algebra.smul_def]
  exact (completedOrder v).mul_mem h hx

theorem divide_away (ne : v ≠ primeAt p) (j : ℕ) {x : Dᵥ}
    (h : (p^j : ℕ) • x ∈ completedOrder v) : x ∈ completedOrder v := by
  have t := scale_order v ((Oᵥ).toSubring.pow_mem (prime_unit_away v p ne) j) h
  rw [← Nat.cast_smul_eq_nsmul (Kᵥ),Nat.cast_pow,smul_smul,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)),
    one_smul] at t
  exact t

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
