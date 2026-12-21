import ACSP.DivisionPower
import ACSP.AdelicNormOne
import Mathlib.Topology.Algebra.Star.Unitary

/-! # Conjugation by an order unit acts trivially on the residue image -/
namespace ACSP.OddDivision
open Filter Topology
noncomputable section
variable {A : Type} [NormedDivisionRing A] [IsUltrametricDist A]

open Hermitian
variable [StarRing A] [NormedStarGroup A] {K : Type} [Field K] [Algebra K A]
    (C : QuaternionModel K A)

omit [IsUltrametricDist A] in
theorem compact_unitary [ProperSpace A] : CompactSpace (unitary A) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0:A) 1).of_isClosed_subset isClosed_unitary
  intro g hg
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_unitary (⟨g,hg⟩ : unitary A)).le

omit [IsUltrametricDist A] [NormedStarGroup A] in
def conjugateUnit (b : Aˣ) (g : unitary A) : unitary A :=
  let x := b * Unitary.toUnits g * b⁻¹
  have h : C.normUnits x = 1 := by
    unfold x
    rw [map_mul,map_mul,map_inv,LocalGroups.Points.unitary_norm,mul_one,mul_inv_cancel]
  have one : x.val * star x.val = 1 := by
    rw [← C.nrd_scalar,show C.nrd x.val = 1 from congrArg Units.val h,map_one]
  ⟨x.val,Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp one,one⟩⟩

omit [IsUltrametricDist A] [NormedStarGroup A] in
def conjugateAction (b : Aˣ) : unitary A ≃* unitary A where
  toFun := conjugateUnit C b
  invFun := conjugateUnit C b⁻¹
  left_inv g := by
    apply Subtype.ext
    change b.inv * (b.val * g.val * b.inv) * b.val = g.val
    rw [← mul_assoc,← mul_assoc,b.inv_val,one_mul,mul_assoc,b.inv_val,mul_one]
  right_inv g := by
    apply Subtype.ext
    change b.val * (b.inv * g.val * b.val) * b.inv = g.val
    rw [← mul_assoc,← mul_assoc,b.val_inv,one_mul,mul_assoc,b.val_inv,mul_one]
  map_mul' g h := by
    apply Subtype.ext
    change b.val * (g.val * h.val) * b.inv = b.val * g.val * b.inv * (b.val * h.val * b.inv)
    simp only [mul_assoc,← mul_assoc b.inv b.val,b.inv_val,one_mul]

theorem conjugate_residue {k : Type} [Field k] (π : order A →+* k)
    (b : Aˣ) (hb : ‖b.val‖ = 1) (g : unitary A) :
    (redUnits π).rangeRestrict (conjugateAction C b g) = (redUnits π).rangeRestrict g := by
  have hi : ‖b.inv‖ = 1 := by
    rw [Units.inv_eq_val_inv,Units.val_inv_eq_inv_val,norm_inv,hb,inv_one]
  let x : order A := ⟨b.val,hb.le⟩
  let y : order A := ⟨b.inv,hi.le⟩
  have eq : x*y = 1 := Subtype.ext b.val_inv
  apply Subtype.ext
  apply Units.ext
  change π (x * integralValue g * y) = π (integralValue g)
  rw [map_mul,map_mul,mul_comm (π x),mul_assoc,← map_mul,eq,map_one,mul_one]

end
end ACSP.OddDivision

