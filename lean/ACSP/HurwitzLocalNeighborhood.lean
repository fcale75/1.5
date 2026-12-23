import ACSP.HurwitzSmallEntries

/-! # An open neighbourhood detecting reduction of the integral rows modulo p -/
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
variable {p : ℕ} [Fact p.Prime] (e : ℚ_[p] ≃+* v.adicCompletion ℚ)

def closeToOne : Set (atPlace v).toSubgroup :=
  {x | ∀ i j, LocalIsometry.rows x.val i j -
    LocalIsometry.rows (1 : points hamilton signature v) i j ∈ small v e}

theorem close_open (ct : Continuous e.symm) : IsOpen (closeToOne v e) := by
  have a : Continuous (fun x : (atPlace v).toSubgroup => LocalIsometry.rows x.val) :=
    (LocalIsometry.embedding _ _).continuous.comp continuous_subtype_val
  unfold closeToOne
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  exact (small_open v e ct).preimage (((continuous_apply_apply i j).comp a).sub continuous_const)

theorem close_one : 1 ∈ closeToOne v e := by
  intro i j
  change LocalIsometry.rows (1 : points hamilton signature v) i j - _ ∈ _
  rw [sub_self]
  exact small_zero v e

theorem local_difference (g : G₀) (i j : Fin 3) :
    LocalIsometry.rows ((F₀).loc v g) i j -
      LocalIsometry.rows (1 : points hamilton signature v) i j =
      hamilton.toLocal (ι) ((rowMatrix g - 1) i j) := by
  have h := rational_row v 1 i j
  rw [map_one,rowMatrix_one] at h
  erw [rational_row,h,Matrix.sub_apply,map_sub]
  rfl

def localMap : Linear →* (atPlace v).toSubgroup :=
  (((F₀).loc v).comp toPlane).codRestrict (atPlace v).toSubgroup
    (fun g => (show toPlane g ∈ ACSP.Arithmetic.lattice (δ₀) box.level from
      integral_lattice.symm ▸ (show toPlane g ∈ toPlane.range from ⟨g,rfl⟩)) v)

theorem close_divides (g : Linear) (h : localMap v g ∈ closeToOne v e) :
    ∀ i j, ∃ y ∈ order, (rowMatrix (toPlane g) - 1) i j = (p : Q) * y := by
  intro i j
  have a := (toPlane_range _).mp (show toPlane g ∈ toPlane.range from ⟨g,rfl⟩)
  apply small_divides v e (order.sub_mem (a i j) (integral_one i j))
  erw [← local_difference v (toPlane g) i j]
  exact h i j

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
