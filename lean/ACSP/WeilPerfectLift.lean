import Mathlib.GroupTheory.IsPerfect

/-! The derived subgroup of a central extension of a perfect group
is perfect and still projects onto the base. -/
namespace ACSP.Theta
open scoped commutatorElement
variable {G H : Type} [Group G] [Group H] [Group.IsPerfect H]

theorem perfect_lift (p : G →* H) (onto : Function.Surjective p)
    (central : p.ker ≤ Subgroup.center G) :
    Function.Surjective (p.comp (commutator G).subtype) ∧ Group.IsPerfect (commutator G) := by
  have full : (commutator G).map p = ⊤ := by
    rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top,MonoidHom.range_eq_top.mpr onto]
    exact Group.IsPerfect.commutator_eq_top (G := H)
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := Subgroup.mem_map.mp (show h ∈ (commutator G).map p by rw [full]; trivial)
    exact ⟨⟨x,hx⟩,e⟩
  have eq : commutator G ⊔ Subgroup.center G = ⊤ := by
    apply top_unique
    have h : commutator G ⊔ p.ker = ⊤ := by
      rw [← Subgroup.comap_map_eq,full,Subgroup.comap_top]
    exact h.ge.trans (sup_le_sup_left central _)
  apply Subgroup.isPerfect_iff.mpr
  calc
    _ = ⁅commutator G ⊔ Subgroup.center G, commutator G⁆ := by
      rw [Subgroup.commutator_sup_right,Subgroup.commutator_center_left,sup_bot_eq]
    _ = ⁅(⊤ : Subgroup G), commutator G⁆ := by rw [eq]
    _ = ⁅(⊤ : Subgroup G), commutator G ⊔ Subgroup.center G⁆ := by
      rw [Subgroup.commutator_sup_left,Subgroup.commutator_center_right,sup_bot_eq]
    _ = commutator G := by rw [eq,commutator_def]

end ACSP.Theta
