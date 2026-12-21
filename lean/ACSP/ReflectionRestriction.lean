import ACSP.PlaneToPair

/-! # Restricting the affine action to a smaller congruence kernel

Use the intersection of the kernel with the closure of a rational
subgroup. A rational commutation relation passes to this intersection,
and rational conjugation carries one such subgroup into another.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Kernel Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {Γ G Δ : Type} [Group Γ] [Group G] [Group Δ] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : Γ →* G} {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    (i : lattice ρ U →* Δ)

def inside (ρ : Γ →* G) (U : OpenSubgroup G) (S : Subgroup Γ) :
    Subgroup (p ρ U).ker :=
  (S.map (j ρ U)).topologicalClosure.comap (p ρ U).ker.subtype

def onLevel : level ρ U →* Hat Δ :=
  (hatMap ((inclusion Δ).comp i)).comp (latticeEquiv ρ U cp).symm.toMonoidHom

theorem cont_level : Continuous (onLevel cp i) :=
  (hatMap_continuous _).comp (latticeEquiv ρ U cp).symm.continuous

theorem at_lattice (x : lattice ρ U) :
    onLevel cp i (atLattice ρ U x) = inclusion Δ (i x) := by
  rw [← latticeEquiv_apply ρ U cp,onLevel,MonoidHom.comp_apply]
  change hatMap _ ((latticeEquiv ρ U cp).symm _) = _
  rw [ContinuousMulEquiv.symm_apply_apply,hatMap_apply]
  rfl

def onKernel : (p ρ U).ker →* Hat Δ :=
  (onLevel cp i).comp (OddTower.inc (p ρ U) U.toSubgroup)

theorem cont_kernel : Continuous (onKernel cp i) :=
  (cont_level cp i).comp (continuous_subtype_val.subtype_mk _)

variable {S T : Subgroup Γ}

theorem commute_inside (s : Δ) (comm : ∀ z : lattice ρ U, z.val ∈ S → Commute (i z) s)
    (x : (p ρ U).ker) (hx : x ∈ inside ρ U S) :
    Commute (onKernel cp i x) (inclusion Δ s) := by
  have acc : x.val ∈ closure (S.map (j ρ U) : Set (GroupOf ρ U)) := hx
  let X := {y : level ρ U | onLevel cp i y * inclusion Δ s ≠ inclusion Δ s * onLevel cp i y}
  have op : IsOpen X := isOpen_ne_fun ((cont_level cp i).mul continuous_const)
    (continuous_const.mul (cont_level cp i))
  have lift := (level_open ρ U).isOpenMap_subtype_val _ op
  by_contra bad
  obtain ⟨_,⟨y,hy,e⟩,a,ha,rfl⟩ := mem_closure_iff.mp acc _ lift
    ⟨OddTower.inc (p ρ U) U.toSubgroup x,bad,rfl⟩
  have m : a ∈ lattice ρ U := show j ρ U a ∈ level ρ U from e ▸ y.property
  let z : lattice ρ U := ⟨a,m⟩
  have eq : y = atLattice ρ U z := Subtype.ext e
  apply hy
  rw [eq,at_lattice]
  exact ((comm z ha).map (inclusion Δ)).eq

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem conjugate_inside (g : Γ) (conj : ∀ z ∈ S, g*z*g⁻¹ ∈ T)
    (x : (p ρ U).ker) (hx : x ∈ inside ρ U S) :
    j ρ U g • x ∈ inside ρ U T := by
  let f := fun y => j ρ U g * y * (j ρ U g)⁻¹
  have ct : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  suffices h : f x.val ∈ (T.map (j ρ U)).topologicalClosure from h
  refine closure_minimal ?_ ((Subgroup.isClosed_topologicalClosure _).preimage ct)
    (show x.val ∈ closure (S.map (j ρ U) : Set (GroupOf ρ U)) from hx)
  rintro _ ⟨z,hz,rfl⟩
  exact Subgroup.le_topologicalClosure _ ⟨g*z*g⁻¹,conj z hz,by simp [f]⟩

end
end ACSP.Arithmetic.Dihedral
