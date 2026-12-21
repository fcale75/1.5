import ACSP.UnitaryCharacter
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The compact principal subgroups of SL₃

Over the integral subring take all determinant-one matrices of
the form 1+aX. The inverse has the same form because
g⁻¹ = 1 - a g⁻¹ X. The matrix X ranges over a compact space.
-/
namespace ACSP.Depth
open Matrix Shear Topology
open scoped Matrix

variable {O : Type*} [CommRing O]

def principal (a : O) : Subgroup (SpecialLinearGroup (Fin 3) O) where
  carrier := {g | ∃ X : Mat O, g.val = 1 + a • X}
  one_mem' := ⟨0,by simp⟩
  mul_mem' := by
    rintro g h ⟨X,hx⟩ ⟨Y,hy⟩
    refine ⟨X + g.val * Y,?_⟩
    rw [SpecialLinearGroup.coe_mul,hy,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,
      smul_add,← add_assoc,← hx]
  inv_mem' := by
    rintro g ⟨X,hx⟩
    refine ⟨-((g⁻¹).val * X),?_⟩
    have e := congrArg Subtype.val (inv_mul_cancel g)
    rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_one,hx,Matrix.mul_add,
      Matrix.mul_one,Matrix.mul_smul] at e
    rw [smul_neg,← sub_eq_add_neg,eq_sub_iff_add_eq]
    exact e

variable [TopologicalSpace O] [IsTopologicalRing O] [T2Space O] (a : O)

theorem compact_principal [CompactSpace O] : CompactSpace (principal a) := by
  have : CompactSpace (Mat O) := inferInstanceAs (CompactSpace (Fin 3 → Fin 3 → O))
  let f := fun X : Mat O => 1 + a • X
  have cf : Continuous f := continuous_const.add (continuous_const_smul a)
  have compact : IsCompact (Set.range f) := isCompact_range cf
  have c : IsClosed {g : Mat O | g.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have : CompactSpace (SpecialLinearGroup (Fin 3) O) := isCompact_iff_compactSpace.mp c.isCompact
  apply isCompact_iff_compactSpace.mp
  have eq : (principal a : Set (SpecialLinearGroup (Fin 3) O)) =
      (fun g => g.val) ⁻¹' Set.range f := by
    ext g
    exact exists_congr fun _ => eq_comm
  rw [eq]
  have cval : Continuous (fun g : SpecialLinearGroup (Fin 3) O => g.val) := continuous_subtype_val
  exact (compact.isClosed.preimage cval).isCompact

omit [IsTopologicalRing O] [T2Space O] in
theorem disconnected_principal [TotallyDisconnectedSpace O] :
    TotallyDisconnectedSpace (principal a) := by
  have : TotallyDisconnectedSpace (Mat O) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 3 → Fin 3 → O))
  have : TotallyDisconnectedSpace (SpecialLinearGroup (Fin 3) O) :=
    inferInstanceAs (TotallyDisconnectedSpace {g : Mat O // g.det = 1})
  infer_instance

end ACSP.Depth
