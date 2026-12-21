import ACSP.WildSwanTrace

/-! # Eventually the positive lower groups act trivially on the finite extension -/
namespace ACSP.LocalInertia
open Filter Topology
attribute [local instance] closureNorm ultra
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
variable (E : IntermediateField K (AlgebraicClosure K)) {π : AlgebraicClosure K}

theorem integral_moved {g : G} (h : ¬ ∀ x ∈ E, g x = x) :
    ∃ x ∈ E, ‖x‖ ≤ 1 ∧ g x ≠ x := by
  push Not at h
  obtain ⟨x,hx,ne⟩ := h
  by_cases small : ‖x‖ ≤ 1
  · exact ⟨x,hx,small,ne⟩
  refine ⟨x⁻¹,E.inv_mem hx,?_,?_⟩
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge small)
  rwa [map_inv₀,ne_eq,inv_inj]

theorem lower_terminates [FiniteDimensional K E] [IsGalois K E] (small : ‖π‖ < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ g ∈ lowerWild E π m, ∀ x ∈ E, g x = x := by
  let res : G → E → Ω := fun g x => g x.val
  have finite : (Set.range res).Finite := by
    apply (Set.finite_range (fun h : Gal(E/K) => fun x : E => (h x).val)).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨AlgEquiv.restrictNormalHom E g,funext fun x => g.restrictNormal_commutes E x⟩
  have bound : ∀ᶠ m : ℕ in atTop, ∀ f ∈ Set.range res,
      (∀ x : E, ‖x.val‖ ≤ 1 → ‖f x - x.val‖ ≤ ‖π‖^(m+2)) → ∀ x : E, f x = x.val := by
    apply (eventually_all_finite finite).mpr
    rintro _ ⟨g,rfl⟩
    by_cases h : ∀ x ∈ E, g x = x
    · exact Eventually.of_forall fun _ _ x => h _ x.property
    obtain ⟨x,hx,le,ne⟩ := integral_moved E h
    have pos : 0 < ‖g x - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small).eventually
      (gt_mem_nhds pos)] with m hm
    intro acts
    have hi := acts ⟨x,hx⟩ le
    exact False.elim ((lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) small.le
      (show m ≤ m+2 by omega)) hm).not_ge hi)
  filter_upwards [bound] with m hm
  intro g hg x hx
  exact hm (res g) ⟨g,rfl⟩ (fun y => hg.2 _ y.property) ⟨x,hx⟩

end
end ACSP.LocalInertia
