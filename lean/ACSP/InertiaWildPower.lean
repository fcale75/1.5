import ACSP.InertiaWild

/-! # Finite continuous quotients of wild inertia are p-groups -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)

attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra


theorem wild_power [CharZero K] {g : G} (hg : g ∈ wild K) {p : ℕ} (hp : p.Prime)
    (unit : ∀ n : ℕ, ¬ p ∣ n → ‖(n:K)‖ = 1) (S : Set G) (near : S ∈ 𝓝 1) :
    ∃ a : ℕ, g ^ (p^a) ∈ S := by
  obtain ⟨E,hE,sub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp near
  have op := (InfiniteGalois.isOpen_iff_finite E).mpr hE
  have : Finite (G ⧸ E.fixingSubgroup) := Subgroup.quotient_finite_of_isOpen _ op
  have pos : E.fixingSubgroup.index ≠ 0 := Nat.card_pos.ne'
  obtain ⟨m,hm,_,fix⟩ := Subgroup.exists_pow_mem_of_index_ne_zero pos g
  obtain ⟨a,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  rw [pow_mul] at fix
  refine ⟨a,sub ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => ?_)⟩
  exact wild_period ((wild K).pow_mem hg _) (unit n hn)
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp fix x hx)

theorem wild_index [CharZero K] {D : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] (φ : G →* D) (ct : Continuous φ) {p : ℕ} (hp : p.Prime)
    (unit : ∀ n : ℕ, ¬ p ∣ n → ‖(n:K)‖ = 1)
    (N : OpenNormalSubgroup ((wild K).map φ)) :
    ∃ a : ℕ, N.toOpenSubgroup.toSubgroup.index = p ^ a := by
  let H := (wild K).map φ
  let U := N.toOpenSubgroup.toSubgroup
  have : U.Normal := N.isNormal'
  have : Fact p.Prime := ⟨hp⟩
  have : CompactSpace H := isCompact_iff_compactSpace.mp
    (show IsCompact (H : Set D) from wild_closed.isCompact.image ct)
  have : Finite (H ⧸ U) := Subgroup.quotient_finite_of_isOpen _ N.toOpenSubgroup.isOpen
  apply (IsPGroup.iff_card (p := p) («G» := H ⧸ U)).mp
  intro q
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U q
  obtain ⟨g,hg,eq⟩ := x.property
  obtain ⟨S,op,mem⟩ := isOpen_induced_iff.mp N.toOpenSubgroup.isOpen
  have near : φ ⁻¹' S ∈ 𝓝 (1:G) := by
    apply (op.preimage ct).mem_nhds
    rw [Set.mem_preimage,map_one]
    change (1 : H) ∈ Subtype.val ⁻¹' S
    rw [mem]
    exact U.one_mem
  obtain ⟨a,ha⟩ := wild_power hg hp unit _ near
  refine ⟨a,?_⟩
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  change x^(p^a) ∈ (N.toOpenSubgroup : Set H)
  rw [← mem,Set.mem_preimage,Subgroup.coe_pow,← eq,← map_pow]
  exact ha

end
end ACSP.LocalInertia
