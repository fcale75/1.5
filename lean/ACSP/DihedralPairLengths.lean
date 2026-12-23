import ACSP.DihedralAddedLine

/-! # Normalize a vector and its projection by the rational reduced norm theorem -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    (H : Form D V)
variable [Algebra ℚ D] (B : QuaternionModel ℚ D)
local notation "ι" => algebraMap ℚ D

theorem norm_nonnegative (sur : B.NormTheorem) {t : ℚ} (h : 0 ≤ t) :
    ∃ b : D, b * star b = ι t := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨0,by simp⟩
  have pos (σ : ℚ →+* ℝ) : 0 < σ t := by
    rw [← Rat.cast_id t,map_ratCast,Rat.cast_pos]
    exact h
  obtain ⟨b,hb⟩ := sur t h.ne' pos
  exact ⟨b,by rw [← B.nrd_scalar,hb]⟩

theorem normalize_pair (sur : B.NormTheorem) {x y : V} {t u : ℚ}
    (ht : 0 < t) (hu : t ≤ u) (xx : H.h x x = ι t) (yy : H.h y y = ι u)
    (xy : H.h x y = ι u) :
    ∃ b : D, b ≠ 0 ∧ H.h (b • x) (b • x) = 1 ∧
      H.h (b • y) (b • y) = ι (u/t) ∧ H.h (b • x) (b • y) = ι (u/t) ∧
      1 ≤ u/t := by
  obtain ⟨b,hb⟩ := norm_nonnegative B sur (inv_nonneg.mpr ht.le)
  have scale (z w : V) (a : ℚ) (h : H.h z w = ι a) :
      H.h (b • z) (b • w) = ι (a/t) := by
    rw [H.mul_right,H.mul,h,← Algebra.commutes a b,mul_assoc,hb,← map_mul,div_eq_mul_inv]
  have e := scale x x t xx
  rw [div_self ht.ne',map_one] at e
  refine ⟨b,?_,e,scale y y u yy,scale x y u xy,(one_le_div ht).mpr hu⟩
  intro eq
  rw [H.mul,eq,zero_mul] at e
  exact zero_ne_one e

end
end ACSP.Hermitian.Form
