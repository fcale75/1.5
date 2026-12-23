import ACSP.HurwitzCentralComparison
import ACSP.HurwitzMatchedLevel

/-! # The comparison for the Hurwitz lattice from the arithmetic hypotheses -/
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
open Words Sp FiniteModel LevelSpace
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    (lift : LinearLift R C) (S : Splitting (ZMod p)) (cover : HoroballCover)
open OddDivision
local notation "Q₀" => IsometryFactors.actions (factors hamilton signature)
  (standard hamilton signature)
variable {L : LocalGroups (HeightOneSpectrum (𝓞 ℚ))}
    {P : LocalGroups.LocalNorms (F := ℚ) L}
    {J : LocalAlgebras hamilton P}

structure ArithmeticInputs (J : LocalAlgebras hamilton P) : Prop where
  data : SplitDefinite signature J
  strong : (Q₀).SplitStrong
  surf : (Q₀).Surfaces
  plane : ∀ w, CentralAway (δ₀) w
  smaller : ∀ w, CentralInSubgroup (δ₀) (hamilton.stabilizer signature) w
  pair : DenseRange (diagonal hamilton (firstTwo signature))
  dense : DenseRange (δ₀)

set_option maxHeartbeats 3500000 in
theorem integral_comparison [N.Normal] (H : ArithmeticInputs J)
    (words : lift.q = liftWords cover) (red : ∀ x, (lift.r x).val = S.six x)
    (large : 2 < p) (op : Odd p) (classes : TwoClasses p)
    (T : Formulas (ZMod p) (Coeff 2)) :
    Coordinates C T (other T) (onLevel R (Coeff 2)) := by
  have : CharZero Q := (RingHom.charZero_iff (algebraMap ℚ Q).injective).mp inferInstance
  obtain ⟨e,ct,rev⟩ := primeAt_field p
  have odd := primeAt_odd p large
  have split := hamilton_integral (primeAt p) odd
  obtain ⟨M,charts⟩ := matched_level (primeAt p) lift S cover H.dense words red odd split.some
    e ct rev
  exact hurwitz_central_comparison (B := hamilton) (d := signature) (J := J)
    (V := box.level) (lift := lift) (W := box.rest (primeAt p))
    M H.data H.strong H.surf H.plane H.smaller H.pair rfl rfl hamilton_definite hamilton_norms
    (primeAt p) (primeAt_over p) odd split (good_signature _) e rev charts op classes T

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
