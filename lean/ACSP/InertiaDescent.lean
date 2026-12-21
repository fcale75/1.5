import ACSP.InertiaValues

/-! # Descent from the residue field by best approximation -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)

attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra


theorem closest [ProperSpace K] (y : Ω) :
    ∃ a : K, ∀ b : K, ‖y - algebraMap K Ω a‖ ≤ ‖y - algebraMap K Ω b‖ := by
  let ι := algebraMap K Ω
  have iso : Isometry ι := by
    apply Isometry.of_dist_eq
    intro x z
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact norm_base _
  let f := fun b : K => ‖y - ι b‖
  have ct : Continuous f := (continuous_const.sub iso.continuous).norm
  have cp := isCompact_closedBall (0:K) (‖y‖ + ‖y‖)
  have z : (0:K) ∈ Metric.closedBall 0 (‖y‖ + ‖y‖) :=
    Metric.mem_closedBall_self (by positivity)
  obtain ⟨a,_,ha⟩ := cp.exists_isMinOn ⟨0,z⟩ ct.continuousOn
  refine ⟨a,fun b => ?_⟩
  by_cases hb : f b ≤ ‖y‖
  · apply ha
    rw [Metric.mem_closedBall,dist_zero_right,← norm_base b]
    exact (norm_le_norm_sub_add (ι b) y).trans
      (add_le_add_left (by rwa [norm_sub_rev]) _)
  · exact (ha z).trans (by simpa [f] using (lt_of_not_ge hb).le)

theorem descend [ProperSpace K] [CharZero K] (φ : G)
    (res : ∀ x : Ω, ‖x‖ ≤ 1 → φ x = x → ∃ b : K, ‖x - algebraMap K Ω b‖ < 1)
    {y : Ω} (hy : ∀ g ∈ inertia K, g y = y) (fixed : φ y = y) :
    ∃ a : K, algebraMap K Ω a = y := by
  obtain ⟨a,ha⟩ := closest y
  refine ⟨a,?_⟩
  by_contra ne
  let z := y - algebraMap K Ω a
  have pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ne))
  obtain ⟨c,hc⟩ := value z (fun g hg => by unfold z; rw [map_sub,hy g hg,g.commutes])
  let t := algebraMap K Ω c
  have size : ‖t‖ = ‖z‖ := (norm_base c).trans hc
  have nz := norm_pos_iff.mp (size.symm ▸ pos : 0 < ‖t‖)
  have unit : ‖z/t‖ ≤ 1 := by rw [norm_div,size,div_self pos.ne']
  obtain ⟨b,hb⟩ := res (z/t) unit (by
    unfold t z
    rw [map_div₀,map_sub,fixed,φ.commutes,φ.commutes])
  have improve : ‖z - t * algebraMap K Ω b‖ < ‖z‖ := by
    have h := mul_lt_mul_of_pos_left hb (norm_pos_iff.mpr nz)
    rw [← norm_mul,mul_sub,mul_div_cancel₀ _ nz,mul_one,size] at h
    exact h
  have worse := ha (a + c*b)
  rw [map_add,map_mul,← sub_sub] at worse
  exact improve.not_ge worse

theorem generate [ProperSpace K] [CharZero K] (φ : G)
    (res : ∀ x : Ω, ‖x‖ ≤ 1 → φ x = x → ∃ b : K, ‖x - algebraMap K Ω b‖ < 1)
    (H : ClosedSubgroup G) (inc : inertia K ≤ H.toSubgroup) (mem : φ ∈ H) :
    ∀ g : G, g ∈ H := by
  intro g
  change g ∈ H.toSubgroup
  rw [← InfiniteGalois.fixingSubgroup_fixedField H]
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro y hy
  have fix := (IntermediateField.mem_fixedField_iff _ _).mp hy
  obtain ⟨a,rfl⟩ := descend φ res (fun k hk => fix k (inc hk)) (fix φ mem)
  exact g.commutes a

end
end ACSP.LocalInertia
