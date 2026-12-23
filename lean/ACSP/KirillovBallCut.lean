import ACSP.KirillovTwistedOrbit

/-! # Cutting out a ball about one by finite Fourier averaging -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Topology Filter
namespace Model
variable (M : Model τ p)

variable [IsUltrametricDist P] [ProperSpace P]

theorem cut (sm : Smooth τ) (y : Y) (d : Pˣ) :
    ∃ x : Y, ∀ t : Pˣ, M.f x t = if ‖t.val-1‖ < ‖d.val‖ then M.f y t else 0 := by
  classical
  obtain ⟨z,hz,nz⟩ := M.primitive
  let r := ‖z‖ / ‖d.val‖
  let S := (M.orbit_finite sm y r).toFinset
  have mem (x : Y) : x ∈ S ↔ ∃ b : P, ‖b‖ ≤ r ∧ M.translate y b = x := by
    simp only [S,Set.Finite.mem_toFinset,Set.mem_image,Metric.mem_closedBall,dist_zero_right]
  have card : (S.card : ℂ) ≠ 0 := by
    have hr : 0 ≤ r := by unfold r; positivity
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨_,(mem _).mpr ⟨0,by simpa using hr,rfl⟩⟩).ne'
  let s := ∑ a ∈ S, a
  refine ⟨(S.card : ℂ)⁻¹ • s,fun t => ?_⟩
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  have eval : M.f s t = ∑ a ∈ S, M.f a t := by rw [show s = ∑ a ∈ S, a from rfl,map_sum,Finset.sum_apply]
  split
  next small =>
    have all (a : Y) (ha : a ∈ S) : M.f a t = M.f y t := by
      obtain ⟨b,hb,rfl⟩ := (mem a).mp ha
      have bd := M.greatest ((t.val-1)/d.val)
        (by rw [norm_div,div_lt_one (norm_pos_iff.mpr d.ne_zero)]; exact small)
      have bound : ‖(t.val-1)*b‖ ≤ 1 := by
        rw [norm_mul]
        apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
        rw [show r = ‖z‖ / ‖d.val‖ from rfl,← mul_div_assoc,mul_comm,mul_div_assoc,← norm_div]
        exact (mul_le_mul_of_nonneg_left bd (norm_nonneg _)).trans_eq hz
      rw [M.translate_value,M.integral _ bound]
      exact one_mul _
    rw [eval,Finset.sum_congr rfl all,Finset.sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ card]
  next large =>
    have le := le_of_not_gt large
    have pos := (norm_pos_iff.mpr d.ne_zero).trans_le le
    let b := z / (t.val-1)
    have hb : ‖b‖ ≤ r := by
      unfold b r
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr d.ne_zero) le
    have perm : ∑ a ∈ S, M.f (M.translate a b) t = ∑ a ∈ S, M.f a t := by
      refine Finset.sum_bij (fun a _ => M.translate a b) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        obtain ⟨w,hw,rfl⟩ := (mem a).mp ha
        exact (mem _).mpr ⟨b+w,(norm_add_le_max _ _).trans (max_le hb hw),
          (M.translate_add y b w).symm⟩
      · exact fun _ _ _ _ h => M.translate_injective b h
      intro a ha
      obtain ⟨w,hw,rfl⟩ := (mem a).mp ha
      refine ⟨_,(mem _).mpr ⟨-b+w,(norm_add_le_max _ _).trans
        (max_le (by rwa [norm_neg]) hw),rfl⟩,?_⟩
      rw [M.translate_add,add_neg_cancel_left]
    simp only [translate_value,← Finset.mul_sum,← eval] at perm
    rw [show (t.val-1)*b = z from mul_div_cancel₀ _ (norm_pos_iff.mp pos)] at perm
    have zero : M.f s t = 0 := by
      by_contra ne
      exact nz (Additive.toMul.injective (Units.ext
        (mul_right_cancel₀ ne (perm.trans (one_mul _).symm))))
    rw [zero,mul_zero]

end Model
end
end ACSP.ClassSet.Kirillov
