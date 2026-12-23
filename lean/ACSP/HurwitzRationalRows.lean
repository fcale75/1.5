import ACSP.HurwitzIntegralMultiple

/-! # Principal congruences in the rational diagonal basis -/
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
open Matrix
open scoped Matrix
variable (c : HamiltonSplit.Integral hamilton v)
    (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal)
local notation "P₀" => LocalGroups.Place.factor (secondPlace c signature)
local notation "e₀" => Pi.basisFun (hamilton.completed v) (Fin 3)

theorem row_difference (x : G₀) (i j : Fin 3) :
    (LocalIsometry.rows ((F₀).loc v x) i - (e₀) i) j =
      hamilton.toLocal (ι) ((rowMatrix x - 1) i j) := by
  have a := rational_row v (1 : G₀) i j
  erw [map_one,rowMatrix_one] at a
  rw [Pi.sub_apply,Matrix.sub_apply,map_sub]
  exact congrArg₂ (· - ·) (rational_row v x i j) a

include odd in
theorem split_principal (m : ℕ) (g : GroupSp (Fin 3) Kᵥ) :
    Principal (Oᵥ).toSubring (m : Kᵥ) g ↔
      ∀ i, Multiple (LocalIsometry.vectors (Fin 3) (completedOrder v : Set Dᵥ)) m
        (LocalIsometry.rows (secondChart c signature g) i - (e₀) i) := by
  rw [odd_lattice v odd]
  exact principal_rows (Oᵥ).toSubring m (hamilton.localModel (ι))
    (localDiagonal signature (ι)) c.δ c.adj (IntegralCoefficients.lattice hamilton v)
    (good_signature v) c.order g

include odd in
theorem rational_principal (m : ℕ) (x : G₀) :
    Principal (Oᵥ).toSubring (m : Kᵥ) ((P₀).proj ((δ₀) x)) ↔
    ∀ i j, Multiple (completedOrder v : Set (Dᵥ)) m
      (hamilton.toLocal (ι) ((rowMatrix x - 1) i j)) := by
  have a : secondChart c signature ((P₀).proj ((δ₀) x)) = (F₀).loc v x :=
    (secondChart c signature).apply_symm_apply _
  rw [split_principal v c odd m]
  erw [a]
  refine forall_congr' fun i => ?_
  refine (multiple_pi (fun _ => (completedOrder v : Set (Dᵥ))) m _).trans ?_
  exact forall_congr' fun j =>
    congrArg (Multiple (completedOrder v : Set (Dᵥ)) m) (row_difference v x i j) |>.to_iff

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
