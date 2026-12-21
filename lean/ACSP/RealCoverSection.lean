import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Group.Basic

/-! # A central covering of a simply connected topological group splits -/
namespace ACSP.Milnor
noncomputable section
open Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

theorem covering_section (p : H →* G) (hp : IsCoveringMap p) :
    ∃ s : G →* H, Continuous s ∧ ∀ x, p (s x) = x := by
  obtain ⟨s,⟨one,eq⟩,_⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id G) 1 1 (map_one p)
  have e (x : G) : p (s x) = x := congrFun eq x
  have mul (x y : G) : s (x*y) = s x * s y := by
    have m : (fun z => s (x*z)) = (fun z => s x * s z) := by
      apply hp.eq_of_comp_eq (s.continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul s.continuous) _ 1
      · simp [one]
      funext z
      change p (s (x*z)) = p (s x * s z)
      rw [map_mul p,e,e,e]
    exact congrFun m y
  exact ⟨MonoidHom.mk' s mul,s.continuous,e⟩

theorem covering_retraction (p : H →* G) (hp : IsCoveringMap p)
    (cent : p.ker ≤ Subgroup.center H) :
    ∃ r : H →* p.ker, ∀ x : p.ker, r x.val = x := by
  obtain ⟨s,_,e⟩ := covering_section p hp
  let r := fun h : H => h * (s (p h))⁻¹
  have mem (x : H) : r x ∈ p.ker := by
    rw [MonoidHom.mem_ker]
    unfold r
    rw [map_mul,map_inv,e,mul_inv_cancel]
  have mul (x y : H) : r (x*y) = r x * r y := by
    have comm := Subgroup.mem_center_iff.mp (cent (mem y)) (s (p x))⁻¹
    unfold r
    rw [map_mul,map_mul,mul_inv_rev,mul_assoc x,mul_assoc x,← mul_assoc y]
    exact congrArg (x * ·) comm.symm
  refine ⟨MonoidHom.mk' (fun x => (⟨r x,mem x⟩ : p.ker)) (fun x y => Subtype.ext (mul x y)),?_⟩
  intro x
  apply Subtype.ext
  change x.val * (s (p x.val))⁻¹ = x.val
  rw [show p x.val = 1 from x.property,map_one,inv_one,mul_one]

end
end ACSP.Milnor
