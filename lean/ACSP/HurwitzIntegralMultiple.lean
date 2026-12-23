import ACSP.HurwitzPrimeAway

/-! # A rational integral quaternion is divisible by a power of p precisely when it is so at p -/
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
local notation "w₀" => primeAt p
local notation "ι₀" => scalarMap (primeAt p)
local notation "D₀" => hamilton.completed (primeAt p)
local notation "K₀" => HeightOneSpectrum.adicCompletion ℚ (primeAt p)
local notation "O₀" => HeightOneSpectrum.adicCompletionIntegers ℚ (primeAt p)

theorem multiple_at_prime (j : ℕ) {x : Q} (hx : x ∈ order) :
    Multiple (order : Set Q) (p^j) x ↔
    Multiple (completedOrder (w₀) : Set (D₀)) (p^j) (hamilton.toLocal (ι₀) x) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(order_iff y).mp hy (w₀),map_nsmul _ _ _⟩
  rintro ⟨z,hz,e⟩
  have nz := pow_ne_zero j (Fact.out : p.Prime).ne_zero
  let y := ((↑(p^j : ℕ) : ℚ)⁻¹) • x
  have h : x = (p^j : ℕ) • y := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact (smul_inv_smul₀ (Nat.cast_ne_zero.mpr nz) x).symm
  refine ⟨y,(order_iff y).mpr ?_,h⟩
  intro w
  have a : hamilton.toLocal (scalarMap w) x =
      (p^j : ℕ) • hamilton.toLocal (scalarMap w) y :=
    (congrArg (hamilton.toLocal (scalarMap w)) h).trans (map_nsmul _ _ _)
  by_cases hw : w = (w₀)
  · subst w
    have b := a.symm.trans e
    rw [← Nat.cast_smul_eq_nsmul (K₀),← Nat.cast_smul_eq_nsmul (K₀)] at b
    have u := smul_right_injective (D₀) (Nat.cast_ne_zero.mpr nz : (↑(p^j : ℕ) : K₀) ≠ 0) b
    rw [u]
    exact hz
  apply divide_away w p hw j
  erw [← a]
  exact (order_iff x).mp hx w

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
