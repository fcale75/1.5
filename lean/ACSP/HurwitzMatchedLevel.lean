import ACSP.HurwitzOddTrace

/-! # The adelic level realizing the two given reductions -/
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

set_option maxHeartbeats 2300000 in
theorem matched_level (dense : DenseRange (δ₀))
    (words : lift.q = liftWords cover) (red : ∀ x, (lift.r x).val = S.six x)
    (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal) (c : HamiltonSplit.Integral hamilton v)
    (e : ℚ_[p] ≃+* v.adicCompletion ℚ) (ct : Continuous e) (ct' : Continuous e.symm) :
    ∃ M : AdelicLevel lift (δ₀) box.level (box.rest v),
      RankTransfer.Compatible e M.place.incl (secondPlace c signature).factor.incl := by
  have trace (g : Linear) : (lift.r g).val.trace =
      (oddReduction (oddPlace v e ct ct' c) (odd_standard v e ct ct' c odd) g).val.trace :=
    (congrArg Matrix.trace (red g)).trans (agree_trace v e ct ct' c odd S g)
  exact realize_trace (oddPlace v e ct ct' c) (odd_standard v e ct ct' c odd) lift
    (odd_compatible v e ct ct' c) cover dense odd words trace

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
