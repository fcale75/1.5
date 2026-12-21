import ACSP.SimpleProjective
import Mathlib.Algebra.Group.Subgroup.Finite

/-! # A normal subgroup of a product of simple perfect groups -/
namespace ACSP.SplitSL
open scoped commutatorElement
variable {I G : Type} [Group G] [IsSimpleGroup G] [Group.IsPerfect G]

theorem normal_product [Finite I] (N : Subgroup (I → G)) (normal : N.Normal)
    (active : ∀ i, ∃ x ∈ N, x i ≠ 1) : N = ⊤ := by
  classical
  have onto (i : I) (a : G) : ∃ x ∈ N, x i = a := by
    let f := Pi.evalMonoidHom (fun _ : I => G) i
    have sur : Function.Surjective f := fun g => ⟨fun _ => g,rfl⟩
    have top : N.map f = ⊤ := by
      apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (normal.map f sur)).resolve_left
      intro bot
      obtain ⟨x,hx,ne⟩ := active i
      have h : f x ∈ N.map f := ⟨x,hx,rfl⟩
      rw [bot] at h
      exact ne h
    exact show a ∈ N.map f from top.symm ▸ Subgroup.mem_top a
  have full : Subgroup.pi Set.univ (fun _ : I => (⊤ : Subgroup G)) ≤ N := by
    apply Subgroup.pi_le_iff.mpr
    intro i
    let s := MonoidHom.mulSingle (fun _ : I => G) i
    change Subgroup.map s ⊤ ≤ N
    rw [Subgroup.map_le_iff_le_comap,← Group.IsPerfect.commutator_eq_top]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    obtain ⟨x,hx,rfl⟩ := onto i a
    have eq : s ⁅x i,b⁆ = x * (s b * x⁻¹ * (s b)⁻¹) := by
      funext j
      by_cases e : j = i
      · subst j
        simp [s,commutatorElement_def,mul_assoc]
      simp [s,e,commutatorElement_def]
    exact Subgroup.mem_comap.mpr (eq.symm ▸ N.mul_mem hx (normal.conj_mem _ (N.inv_mem hx) _))
  exact top_unique (fun x _ => full (fun _ _ => Subgroup.mem_top _))

omit [IsSimpleGroup G] in
theorem perfect_product [Finite I] : Group.IsPerfect (I → G) := by
  classical
  constructor
  apply top_unique
  have full : Subgroup.pi Set.univ (fun _ : I => (⊤ : Subgroup G)) ≤ commutator (I → G) := by
    apply Subgroup.pi_le_iff.mpr
    intro i
    rw [Subgroup.map_le_iff_le_comap,← Group.IsPerfect.commutator_eq_top]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [Subgroup.mem_comap,map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact fun _ _ => full (fun _ _ => Subgroup.mem_top _)

end ACSP.SplitSL
