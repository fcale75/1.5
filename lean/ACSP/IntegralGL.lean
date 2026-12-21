import ACSP.FullSplitLevel
import ACSP.TraceKernel

/-! # The integral general linear group at a split place -/
namespace ACSP.ClassSet
open Matrix Sp.Line
noncomputable section

variable {P : Type} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    {O : Subring P}

omit [TopologicalSpace P] [IsTopologicalRing P] in
theorem integralGL.iff_units {g : GL (Fin 2) P} :
    integralGL O g ↔ g ∈ (integralRing O).toSubmonoid.units := by
  rw [Submonoid.mem_units_iff]
  exact and_congr mem_integralRing.symm mem_integralRing.symm

theorem integralGL.isOpen (op : IsOpen (O : Set P)) :
    IsOpen ((integralRing O).toSubmonoid.units : Set (GL (Fin 2) P)) := by
  have h : IsOpen (integralRing O : Set (Binary P)) := by
    have eq : (integralRing O : Set (Binary P)) =
        ⋂ i, ⋂ j, {M : Binary P | M i j ∈ O} := by
      ext M
      simp only [SetLike.mem_coe,mem_integralRing,Set.mem_iInter,Set.mem_ofPred_eq]
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      op.preimage (continuous_id.matrix_elem i j)
  exact (h.preimage Units.continuous_val).inter (h.preimage (Units.continuous_val.comp continuous_inv))

def fullGL (op : IsOpen (O : Set P)) : OpenSubgroup (GL (Fin 2) P) :=
  ⟨(integralRing O).toSubmonoid.units,integralGL.isOpen op⟩

theorem fullGL.mem (op : IsOpen (O : Set P)) (g : GL (Fin 2) P) :
    g ∈ fullGL op ↔ integralGL O g := integralGL.iff_units.symm

theorem fullGL.compact [T2Space P] [CompactSpace O] (op : IsOpen (O : Set P)) :
    IsCompact (fullGL op : Set (GL (Fin 2) P)) :=
  Submonoid.units_isCompact (compact_ring O)

end
end ACSP.ClassSet
