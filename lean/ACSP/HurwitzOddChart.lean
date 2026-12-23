import ACSP.HurwitzCompactChart
import ACSP.HurwitzLatticeIdentification
import ACSP.RationalLocalUnits

/-! # The standard local coordinates on the Hurwitz compact open at every odd prime -/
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

def oddPlace (ct : Continuous e) (ct' : Continuous e.symm)
    (c : HamiltonSplit.Integral hamilton v) : (L₀).Place (GroupSp (Fin 3) ℚ_[p]) :=
  placeOver e ct ct' (secondPlace c signature)

include ct ct' in
theorem carries_integers (x : ℚ_[p]) : e x ∈ Oᵥ ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun hx => ?_,fun h => Valued.toNormedField.norm_le_one_iff.mp
    (FiniteIdeles.RationalPlace.maps_integral e ct' h)⟩
  have a := FiniteIdeles.RationalPlace.maps_integral e.symm ct
    (Valued.toNormedField.norm_le_one_iff.mpr (show Valued.v (e x) ≤ 1 from hx))
  rwa [RingEquiv.symm_apply_apply] at a

theorem odd_standard (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal) :
    StandardAt box (oddPlace v e ct ct' c) := by
  intro x
  change secondChart c signature (fieldSp e ct ct' x) ∈ atPlace v ↔ _
  rw [standard_odd v odd]
  refine (second_integral c signature (good_signature v) (fieldSp e ct ct' x)).trans ?_
  exact forall_congr' fun i => forall_congr' fun j => carries_integers v e ct ct' (x.val i j)

theorem odd_compatible :
    RankTransfer.Compatible e (oddPlace v e ct ct' c).factor.incl
      (secondPlace c signature).factor.incl :=
  field_compatible e ct ct' _

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
