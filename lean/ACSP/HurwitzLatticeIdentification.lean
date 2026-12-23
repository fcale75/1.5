import ACSP.HurwitzIntegralBox
import ACSP.CosetOrbits

/-! # The rational points of the compact open level are the Hurwitz matrix group -/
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

theorem basis_row (g : G₀) (m n : Fin 3) :
    g.val (Pi.basisFun Q (Fin 3) m) n = rowMatrix g m n := by
  rw [← rowMatrix_act]
  simp [Pi.basisFun_apply]

theorem rational_row (g : G₀) (m n : Fin 3) :
    LocalIsometry.rows ((F₀).loc v g) m n = hamilton.toLocal (ι) (rowMatrix g m n) := by
  change ((F₀).model v ((F₀).loc v g)).val
    (Pi.basisFun (hamilton.completed v) (Fin 3) m) n = _
  erw [IsometryFactors.loc_apply,← basis_map (hamilton.toLocal (ι)) m,
    localGroup,extendGroup_point]
  exact congrArg (hamilton.toLocal (ι)) (basis_row g m n)

theorem rational_atPlace (g : G₀) :
    (F₀).loc v g ∈ atPlace v ↔
      (∀ m n, hamilton.toLocal (ι) (rowMatrix g m n) ∈ completedOrder v) ∧
      (∀ m n, hamilton.toLocal (ι) (rowMatrix g⁻¹ m n) ∈ completedOrder v) := by
  erw [mem_atPlace v ((F₀).loc v g),← map_inv ((F₀).loc v)]
  simp only [rational_row]
  rfl

theorem integral_lattice : ACSP.Arithmetic.lattice (δ₀) box.level = toPlane.range := by
  apply Subgroup.ext
  intro g
  constructor
  · intro h
    apply (toPlane_range g).mpr
    intro m n
    exact (order_iff _).mpr (fun w => ((rational_atPlace w g).mp (h w)).1 m n)
  intro h w
  have a := (toPlane_range g).mp h
  have b := (toPlane_range g⁻¹).mp (toPlane.range.inv_mem h)
  exact (rational_atPlace w g).mpr ⟨fun m n => (order_iff _).mp (a m n) w,
    fun m n => (order_iff _).mp (b m n) w⟩

def integralEquiv : Linear ≃* ACSP.Arithmetic.lattice (δ₀) box.level :=
  (MulEquiv.ofBijective toPlane.rangeRestrict
    ⟨fun _ _ e => toPlane_injective (congrArg Subtype.val e),toPlane.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr integral_lattice.symm)

theorem integralEquiv_val (g : Linear) : (integralEquiv g).val = toPlane g := rfl

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
