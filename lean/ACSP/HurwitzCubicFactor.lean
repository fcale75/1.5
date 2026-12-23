import ACSP.HurwitzCubicLevel

/-! # The cubic condition allows the full integral group at the odd place -/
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
open Sp.Parameter
variable (c : HamiltonSplit.Integral hamilton v)
    (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal)
local notation "P₀" => LocalGroups.Place.factor (secondPlace c signature)
local notation "M₀" => matrices (ValuationSubring.toSubring (Oᵥ)) (Fin 3)

include odd in
theorem odd_chart_mem (g : GroupSp (Fin 3) Kᵥ) :
    secondChart c signature g ∈ box.U v ↔ g ∈ (M₀) := by
  change secondChart c signature g ∈ atPlace v ↔ _
  rw [standard_odd v odd]
  exact second_integral c signature (good_signature v) g

include odd in
theorem odd_integral {x : (L₀).H} (h : x ∈ box.level) : (P₀).proj x ∈ (M₀) := by
  apply (odd_chart_mem v c odd _).mp
  change secondChart c signature ((secondChart c signature).symm (x v)) ∈ box.U v
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact h v

namespace CubicLevel
variable {cover : HoroballCover} (A : CubicLevel cover)

include odd in
theorem odd_inclusion {g : GroupSp (Fin 3) Kᵥ} (h : g ∈ (M₀)) :
    (P₀).incl g ∈ A.level := by
  have ne : v₂ ≠ v := by
    intro e
    have a := primeAt_over 2
    rw [e,Nat.cast_ofNat] at a
    exact odd a
  have m : (P₀).incl g ∈ box.level :=
    box.single_mem v ⟨_,(odd_chart_mem v c odd g).mpr h⟩
  have eq : (box.localFactor (v₂)).proj ⟨_,m⟩ = 1 :=
    Subtype.ext ((L₀).disjoint ne (secondChart c signature g))
  apply (A.level_iff m).mpr
  exact (congrArg (fun y : (box.U (v₂)).toSubgroup => A.χ y) eq).trans (map_one A.χ)

include odd in
theorem away_iff {x : (L₀).H} (h : (P₀).proj x ∈ (M₀)) :
    (P₀).outside x ∈ A.level ↔ x ∈ A.level := by
  have a := A.odd_inclusion v c odd h
  change x * ((P₀).incl ((P₀).proj x))⁻¹ ∈ A.level ↔ x ∈ A.level
  constructor
  · intro b
    have e := A.level.mul_mem b a
    rw [inv_mul_cancel_right] at e
    exact e
  exact fun b => A.level.mul_mem b (A.level.inv_mem a)

end CubicLevel

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
