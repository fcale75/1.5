import ACSP.ZetaFirstTerm
import ACSP.SplitNewvectorGalois

/-! # Smoothness bounds the negative degrees of the two zeta integrals -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Topology Filter Picard

theorem continuous_upper : Continuous (upper (P := P)) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [upper] <;> fun_prop

namespace Model
variable (M : Model τ p)

theorem bounded (sm : Smooth τ) (y : Y) :
    ∃ m : ℤ, ∀ i : ℤ, i < m → M.f y (p^i) = 0 := by
  have up : upper (0:P) = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper]
  have near : {z : P | τ (upper z) y = y} ∈ 𝓝 (0:P) := by
    have h := ((sm y).comp_continuous continuous_upper).eventually_eq 0
    filter_upwards [h] with z hz
    change τ (upper z) y = τ (upper 0) y at hz
    rwa [up,map_one] at hz
  obtain ⟨δ,dpos,ball⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨b,hb⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) M.small).eventually
    (gt_mem_nhds dpos) |>.exists
  have fixed (z : P) (hz : ‖z‖ ≤ ‖p.val‖^b) : τ (upper z) y = y := by
    apply ball
    rw [Metric.mem_ball,dist_zero_right]
    exact hz.trans_lt hb
  exact ⟨-(b:ℤ),fun i hi => by simpa using (M.upper_iff y b).mp fixed i hi 1 (by simp)⟩

theorem direct_bound (sm : Smooth τ) (y : Y) : ∃ m, vanishesBelow (M.direct y) m :=
  M.bounded sm y

theorem dual_bound (sm : Smooth τ) (y : Y) : ∃ m, vanishesBelow (M.dual y) m := by
  obtain ⟨m,h⟩ := M.bounded sm (τ (swap P) y)
  exact ⟨m,fun i hi => by rw [dual,h i hi,mul_zero]⟩

include M in
theorem greatest (z : P) (h : ‖z‖ < 1) : ‖z‖ ≤ ‖p.val‖ := by
  by_cases hz : z = 0
  · rw [hz,norm_zero]; exact norm_nonneg _
  obtain ⟨i,u,hu,e⟩ := M.decompose (Units.mk0 z hz)
  have eq : ‖z‖ = ‖p.val‖^i := by
    change ‖(Units.mk0 z hz).val‖ = _
    rw [e,norm_shell p i hu]
  rw [eq] at h ⊢
  have pos : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero
  have ip : 0 < i := by
    by_contra! le
    exact h.not_ge (one_le_zpow_of_nonpos₀ pos M.small.le le)
  rw [show i = (i-1)+1 by omega,zpow_add_one₀ pos.ne']
  exact mul_le_of_le_one_left pos.le (zpow_le_one₀ pos M.small.le (by omega))

end Model
end
end ACSP.ClassSet.Kirillov
