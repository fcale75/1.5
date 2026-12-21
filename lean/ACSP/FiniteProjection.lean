import ACSP.AmbientPlane
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Projection to finitely many factors

Surjectivity comes from extending a tuple by the identity. Each target
factor contains a compact open subgroup, so the open mapping theorem applies.
-/
namespace ACSP.LocalGroups
open Topology Filter RestrictedProduct
noncomputable section
variable {ι S : Type} (M : LocalGroups ι) (v : S → ι)

def project : M.H →* ∀ s, M.G (v s) where
  toFun x s := x (v s)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem project_continuous : Continuous (M.project v) :=
  continuous_pi fun s => M.projection (v s)

theorem project_onto [Finite S] (inj : Function.Injective v) :
    Function.Surjective (M.project v) := by
  intro x
  have lift (w : ι) : ∃ g : M.H, (∀ i, v i = w → g (v i) = x i) ∧
      (w ∉ Set.range v → g = 1) := by
    by_cases h : w ∈ Set.range v
    · obtain ⟨s,rfl⟩ := h
      refine ⟨(M.factor (v s)).incl (x s),?_,fun e => (e ⟨s,rfl⟩).elim⟩
      intro i eq
      obtain rfl := inj eq
      exact (M.factor (v i)).left _
    exact ⟨1,fun i e => (h ⟨i,e⟩).elim,fun _ => rfl⟩
  choose g eq out using lift
  have good : ∀ᶠ w in cofinite, g w w ∈ M.K w := by
    filter_upwards [(Set.finite_range v).compl_mem_cofinite] with w hw
    rw [out w hw]
    exact (M.K w).one_mem
  exact ⟨RestrictedProduct.mk (fun w => g w w) good,funext fun i => eq (v i) i rfl⟩

theorem locally_compact (i : ι) : LocallyCompactSpace (M.G i) :=
  (isCompact_iff_compactSpace.mpr (M.compact i)).locallyCompactSpace_of_mem_nhds_of_group
    ((M.K i).isOpen.mem_nhds (M.K i).one_mem)

theorem project_open [SigmaCompactSpace M.H] [Finite S] (inj : Function.Injective v) :
    IsOpenMap (M.project v) := by
  let _ : ∀ i, LocallyCompactSpace (M.G i) := M.locally_compact
  exact (M.project v).isOpenMap_of_sigmaCompact (M.project_onto v inj) (M.project_continuous v)

theorem project_ker {w : ι} (hw : w ∈ Set.range v) :
    (M.project v).ker ≤ (M.factor w).proj.ker := by
  obtain ⟨s,rfl⟩ := hw
  exact fun _ h => congrFun (MonoidHom.mem_ker.mp h) s

end
end ACSP.LocalGroups
