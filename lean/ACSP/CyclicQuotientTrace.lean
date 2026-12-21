import ACSP.CommutatorTraceCriterion

/-! # For a cyclic quotient the inertial trace suffices

The two characters on the normal subgroup extend to the group.
Every commutator belongs to the subgroup and both characters
take the value one on it. -/
namespace ACSP.TwoLines
open Matrix
open scoped commutatorElement
noncomputable section
variable {G k : Type} [Group G] [Field k] [IsAlgClosed k] (N : Subgroup G)
    [N.Normal] (φ : G)

omit [Field k] [IsAlgClosed k] in
theorem commutator_cyclic_quotient (x y : ↥(N ⊔ Subgroup.zpowers φ)) :
    ⁅x.val,y.val⁆ ∈ N := by
  let q := QuotientGroup.mk' N
  have pow (g : ↥(N ⊔ Subgroup.zpowers φ)) : ∃ n : ℤ, q g.val = q φ ^ n := by
    obtain ⟨u,hu,v,hv,eq⟩ := Subgroup.mem_sup_of_normal_left.mp g.property
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
    refine ⟨n,?_⟩
    rw [← eq,map_mul,show q u = 1 from (QuotientGroup.eq_one_iff _).mpr hu,one_mul,map_zpow]
  obtain ⟨i,hi⟩ := pow x
  obtain ⟨j,hj⟩ := pow y
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅x.val,y.val⁆ = 1
  rw [map_commutatorElement,hi,hj,commutatorElement_eq_one_iff_mul_comm]
  exact ((Commute.refl _).zpow_zpow i j).eq

theorem trace_split_cyclic_quotient (ρ : G →* GL (Fin 2) k)
    (a b : G →* kˣ) (tr : ∀ g ∈ N, (ρ g).val.trace = (a g).val + (b g).val) :
    ∃ α β : ↥(N ⊔ Subgroup.zpowers φ) →* kˣ, ∀ g : ↥(N ⊔ Subgroup.zpowers φ),
      (ρ g.val).val.trace = (α g).val + (β g).val := by
  apply trace_split_commutators (ρ.comp (N ⊔ Subgroup.zpowers φ).subtype)
  intro x y
  change (ρ ⁅x.val,y.val⁆).val.trace = 2
  rw [tr _ (commutator_cyclic_quotient N φ x y),map_commutatorElement,map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _),
    commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _),Units.val_one,one_add_one_eq_two]

end
end ACSP.TwoLines
