import ACSP.OccurrenceCoordinates
import ACSP.ChangeArithmeticLevel
import ACSP.LatticeGenerators

/-!
# Passing from one compact open level to any other

Commensurability transports finite generation. Independence of the
arithmetic completion identifies the congruence kernels themselves.
-/
namespace ACSP.Arithmetic
open Kernel
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : R →* G) (U W : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (cw : IsCompact (W : Set G))

def Generated (ρ : R →* G) : Prop :=
  ∃ V : OpenSubgroup G, IsCompact (V : Set G) ∧ Group.FG (lattice ρ V)

omit [IsTopologicalGroup G] in
theorem Generated.coordinates {D : Type} [Group D] (α : D ≃* R) (h : Generated ρ) :
    Generated (ρ.comp α.toMonoidHom) := by
  obtain ⟨V,cv,hv⟩ := h
  exact ⟨V,cv,change_lattice_fg α⟩

include cp in
theorem Generated.fg (gen : Generated ρ) : Group.FG (lattice ρ U) := by
  obtain ⟨V,cv,h⟩ := gen
  apply Picard.Sim.Cosets.fg_interchange (lattice ρ V)
  · simpa only [top_inf_eq] using Picard.Sim.Cosets.inverse_index
      ⊤ ρ V.toSubgroup U.toSubgroup U.isOpen cv
  simpa only [top_inf_eq] using Picard.Sim.Cosets.inverse_index
    ⊤ ρ U.toSubgroup V.toSubgroup V.isOpen cp

variable [T2Space G] [TotallyDisconnectedSpace G] (dense : DenseRange ρ)
include dense

theorem kernel_at_levels :
    Nonempty ((congruence ρ U cp).ker ≃ₜ* (congruence ρ W cw).ker) := by
  obtain ⟨e,_,h⟩ := change_level ρ U W cp cw dense
  let a : (p ρ U).ker ≃ₜ* (p ρ W).ker := TowerCoordinates.over e h ⊥
  exact ⟨((kernelEquiv ρ U cp).trans a).trans (kernelEquiv ρ W cw).symm⟩

theorem infinite_at_levels (inf : Infinite (Ab (congruence ρ U cp).ker)) :
    Infinite (Ab (congruence ρ W cw).ker) ∧ Infinite (congruence ρ W cw).ker := by
  let a := (kernel_at_levels ρ U W cp cw dense).some
  have : Infinite (Ab (congruence ρ W cw).ker) :=
    Infinite.of_injective (abEquiv a) (abEquiv a).injective
  have : Infinite (TopologicalAbelianization (congruence ρ W cw).ker) := this
  exact ⟨this,Infinite.of_surjective (q (congruence ρ W cw).ker) onto⟩

end
end ACSP.Arithmetic
