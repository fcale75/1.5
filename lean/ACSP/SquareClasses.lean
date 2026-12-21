import ACSP.LocalPower
import Mathlib.Analysis.Normed.Field.ProperSpace

/-!
# Finite square classes

Every class meets a fixed compact annulus since we may divide by
an arbitrary even power. Near any nonzero point the square class
is constant by the inverse function theorem.
-/
namespace ACSP.LocalPower
open Filter Topology
variable {P : Type*} [NontriviallyNormedField P] [CharZero P] [ProperSpace P]

omit [CharZero P] [ProperSpace P] in
theorem in_annulus {a b : P} (ha : 1 < ‖a‖) (hb : b ≠ 0) :
    ∃ y s : P, 1 ≤ ‖y‖ ∧ ‖y‖ ≤ ‖a‖^2 ∧ s ≠ 0 ∧ b = y * s^2 := by
  have h : 1 < ‖a‖^2 := one_lt_pow₀ ha (by decide)
  have an : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ha)
  obtain ⟨n,hlo,hhi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hb) h
  have e : ‖(a^n)^2‖ = (‖a‖^2)^n := by
    rw [norm_pow,norm_zpow,← zpow_natCast,← zpow_mul,zpow_mul',zpow_natCast]
  have pos : 0 < (‖a‖^2)^n := zpow_pos (zero_lt_one.trans h) _
  refine ⟨b / (a^n)^2,a^n,?_,?_,zpow_ne_zero _ an,(div_mul_cancel₀ _ (pow_ne_zero _ (zpow_ne_zero _ an))).symm⟩
  · rw [norm_div,e,one_le_div pos]
    exact hlo
  · rw [norm_div,e,div_le_iff₀ pos,mul_comm,← zpow_add_one₀ (zero_lt_one.trans h).ne']
    exact hhi.le

omit [ProperSpace P] in
theorem square_near [CompleteSpace P] {x : P} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ u : P, u ≠ 0 ∧ y = x * u^2 := by
  have roots : ∀ᶠ z in 𝓝 (1:P), ∃ u : P, u ≠ 0 ∧ z = u^2 := by
    rw [← (power P P (m := 2) (by decide)).1,eventually_map]
    filter_upwards [eventually_ne_nhds one_ne_zero] with a ha
    exact ⟨a,ha,rfl⟩
  have ct : Tendsto (fun y => y / x) (𝓝 x) (𝓝 1) := by
    simpa only [div_self hx] using (show Continuous (fun y => y / x) from
      continuous_id.div_const _).tendsto x
  filter_upwards [ct.eventually roots] with y hy
  obtain ⟨u,hu,e⟩ := hy
  exact ⟨u,hu,by rw [← e,mul_div_cancel₀ _ hx]⟩

theorem square_classes (P : Type*) [NontriviallyNormedField P] [ProperSpace P] [CharZero P] :
    ∃ c : Finset P, (∀ x ∈ c, x ≠ 0) ∧
      ∀ b : P, b ≠ 0 → ∃ x ∈ c, ∃ s : P, s ≠ 0 ∧ b = x * s^2 := by
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm P
  let K := Metric.closedBall (0:P) (‖a‖^2) ∩ {x : P | 1 ≤ ‖x‖}
  have cp : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have nz (x) (hx : x ∈ K) : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx.2)
  let U := fun x : P => {y | ∃ u : P, u ≠ 0 ∧ y = x * u^2}
  obtain ⟨c,sub,cover⟩ := cp.elim_nhds_subcover U (fun x h => square_near (nz x h))
  refine ⟨c,fun x h => nz _ (sub x h),?_⟩
  intro b hb
  obtain ⟨y,s,lo,hi,s0,e⟩ := in_annulus ha hb
  have hy : y ∈ K := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hi,lo⟩
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (cover hy)
  obtain ⟨xc,u,u0,eq⟩ := Set.mem_iUnion.mp hx
  exact ⟨x,xc,u*s,mul_ne_zero u0 s0,by rw [mul_pow,e,eq,mul_assoc]⟩

end ACSP.LocalPower
