import ACSP.HurwitzPrincipalEntries

/-! # Comparing the odd local condition with the linear reduction used in the computation -/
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
open Sp ACSP.Hurwitz.Integral
variable {p : ℕ} [Fact p.Prime] (e : ℚ_[p] ≃+* v.adicCompletion ℚ)
    (ct : Continuous e) (ct' : Continuous e.symm)
    (c : HamiltonSplit.Integral hamilton v)
variable (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal)
local notation "i₀" => oddPlace v e ct ct' c
local notation "h₀" => odd_standard v e ct ct' c odd
open Sp.Parameter.Depth
local notation "f₀" => e.toRingHom.comp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
local notation "P₀" => LocalGroups.Place.factor (secondPlace c signature)

theorem odd_projection (g : Linear) :
    (P₀).proj ((δ₀) (toPlane g)) =
      fieldSp e ct ct' (embed p (coordinates box (i₀) (h₀) (integralMap g)).1) := by
  apply (secondChart c signature).injective
  change secondChart c signature ((secondChart c signature).symm ((F₀).loc v (toPlane g))) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact (coordinates_first box (i₀) (h₀) (integralMap g)).symm

open Words FiniteModel LevelSpace
variable {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    (lift : LinearLift R C) (S : Splitting (ZMod p))

include odd ct ct' in
theorem linear_principal (red : ∀ x, (lift.r x).val = S.six x) (g : Linear) :
    Principal (Oᵥ).toSubring ((p : Kᵥ)^1) ((P₀).proj ((δ₀) (toPlane g))) ↔
      lift.r g = 1 := by
  rw [odd_projection v e ct ct' c odd,principal_reduction]
  exact odd_kernel v e ct ct' c odd lift S red g

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
