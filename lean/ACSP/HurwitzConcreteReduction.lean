import ACSP.HurwitzTowerMembers

/-! # Both reduction kernels for the actual arithmetic tower -/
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
open FiniteModel LevelSpace
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    (lift : LinearLift R C) (S : Splitting (ZMod p))
namespace CubicLevel
variable {cover : HoroballCover} (A : CubicLevel cover)
variable (dense : DenseRange (diagonal hamilton signature))
    (c : HamiltonSplit.Integral hamilton (primeAt p))
local notation "T₀" => oddTower (B := hamilton) (d := signature) A.compact dense c
local notation "m₀" => generator_mem (primeAt p) (primeUnit_value p)

set_option maxHeartbeats 2300000 in
theorem concrete (words : lift.q = liftWords cover)
    (red : ∀ x, (lift.r x).val = S.six x) (large : 2 < p) :
    Nonempty (FirstReduction lift (T₀) (m₀)) := by
  have odd := primeAt_odd p large
  obtain ⟨e,ct,rev⟩ := primeAt_field p
  refine ⟨FirstReduction.of_kernels lift (T₀) (m₀) toPlane toPlane_injective
    (A.integral (primeAt p) c odd dense (m₀) 1) ?_ ?_⟩
  · intro a
    rw [words]
    exact A.away_linear (primeAt p) c odd dense a
  intro a
  exact linear_principal (primeAt p) e ct rev c odd lift S red a

end CubicLevel

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
