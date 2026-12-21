import ACSP.RationalQuaternionNorm
import ACSP.ReversalNorms

/-! # Positive values of arbitrary rational quaternion norm forms -/
namespace ACSP.Hermitian
open NumberField QuaternionModel
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Subsingleton (F →+* ℝ)]


namespace QuaternionModel

/-- For positive c, the two slots can each be multiplied independently.
A positive parameter b is the product of the two negative parameters −1 and −b. -/
theorem extend_slot {a c : ℚ} (pos : 0 < c)
    (h : ∀ b : ℚ, b < 0 → Represents a b c) (b : ℚ) (nz : b ≠ 0) : Represents a b c := by
  rcases lt_or_gt_of_ne nz with neg | gt
  · exact h _ neg
  simpa using (h (-1) (by norm_num)).mul_right (h (-b) (neg_lt_zero.mpr gt))
    (by norm_num) (neg_ne_zero.mpr nz) pos.ne'

theorem rational_positive {a b c : ℚ} (na : a ≠ 0) (nb : b ≠ 0) (pos : 0 < c) :
    Represents a b c := by
  refine extend_slot pos (fun z hz => ?_) b nb
  exact (extend_slot pos (fun y hy => rational_norm hz hy pos) a na).flip

end QuaternionModel

theorem positive_of_one_place (σ : F →+* ℝ) : PositiveNorms F := by
  intro a b t₁ t₂ c _ pos
  obtain ⟨x,rfl⟩ := rational_onto F a
  obtain ⟨y,rfl⟩ := rational_onto F b
  obtain ⟨z,rfl⟩ := rational_onto F c
  have nz : 0 < z := by
    have h := pos σ
    change 0 < σ (z : F) at h
    rwa [map_ratCast,Rat.cast_pos] at h
  obtain ⟨r,s,u,v,e⟩ := rational_positive (fun h => t₁ (by rw [h,map_zero]))
    (fun h => t₂ (by rw [h,map_zero])) nz (a := x) (b := y)
  refine ⟨algebraMap ℚ F r,algebraMap ℚ F s,algebraMap ℚ F u,algebraMap ℚ F v,?_⟩
  simpa only [map_sub,map_mul,map_pow] using congrArg (algebraMap ℚ F) e

end
end ACSP.Hermitian
