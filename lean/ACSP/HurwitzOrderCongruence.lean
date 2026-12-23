import ACSP.HurwitzRationalRows

/-! # The local symplectic test is precisely congruence in the Hurwitz order -/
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

variable (c : HamiltonSplit.Integral hamilton (primeAt p))
    (large : 2 < p)
local notation "P₀" => LocalGroups.Place.factor (secondPlace c signature)

include large in
theorem order_congruence (j : ℕ) (g : Linear) :
    Principal (O₀).toSubring ((p : K₀)^j) ((P₀).proj ((δ₀) (toPlane g))) ↔
      Congruent (p^j) g := by
  rw [← Nat.cast_pow,rational_principal (w₀) c (primeAt_odd p large),rows_congruent]
  refine forall_congr' fun i => forall_congr' fun l => ?_
  have a := (toPlane_range (toPlane g)).mp ⟨g,rfl⟩
  exact (multiple_at_prime p j (order.sub_mem (a i l) (integral_one i l))).symm

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
