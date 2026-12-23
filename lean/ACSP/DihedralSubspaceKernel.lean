import ACSP.DihedralHyperplaneDimension
import ACSP.ReflectionRestriction
import ACSP.DihedralImages

/-! # The congruence kernel inside the closure of a pointwise stabilizer -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.Trace Module Kernel Topology
noncomputable section
variable {E V : Type} [DivisionRing E] [StarRing E] [AddCommGroup V] [Module E V]
    (H : Form E V) (L J : Submodule E V)

def fixingSpace : Subgroup H.group where
  carrier := {g | ∀ x ∈ L, g.val x = x}
  one_mem' _ _ := rfl
  mul_mem' := by
    intro g h hg hh x hx
    change g.val (h.val x) = x
    rw [hh x hx,hg x hx]
  inv_mem' := by
    intro g hg x hx
    change g.val.symm x = x
    exact g.val.symm_apply_eq.mpr (hg _ hx).symm

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : H.group →* G) (U : OpenSubgroup G)

def subspaceKernel (L : Submodule E V) : Subgroup (p ρ U).ker :=
  inside ρ U (fixingSpace H L)

theorem subspace_antitone : Antitone (subspaceKernel H ρ U) := by
  intro L J le x hx
  change x.val ∈ closure ((fixingSpace H J).map (j ρ U) : Set (GroupOf ρ U)) at hx
  apply closure_mono _ hx
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g,fun v hv => hg v (le hv),rfl⟩

end
end ACSP.Arithmetic.Dihedral
