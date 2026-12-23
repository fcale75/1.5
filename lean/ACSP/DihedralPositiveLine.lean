import ACSP.DihedralRightFrame

/-! # Positive lines in the original Hermitian space -/
namespace ACSP.Hermitian.Trace
open Module QuaternionModel Isotropic
noncomputable section
variable {F E V : Type} [Field F] [DivisionRing E] [StarRing E] [Algebra F E]
    [AddCommGroup V] [Module E V] (B : QuaternionModel F E)
    {H : Form E V} {σ : F →+* ℝ} {u : V} {a : F}
local notation "ι" => algebraMap F E

include B in
theorem positive_line (defi : B.definite) {x : V} {c : F}
    (eq : H.h x x = ι c) (pos : 0 < σ c) :
    finrank E (Submodule.span E {x}) = 1 ∧ PositiveOn H σ (Submodule.span E {x}) := by
  have nx : x ≠ 0 := by
    intro e
    rw [e,zero_left] at eq
    rw [(ι).injective (eq.symm.trans (map_zero _).symm),map_zero] at pos
    exact lt_irrefl _ pos
  refine ⟨finrank_span_singleton nx,?_⟩
  intro y hy ny d hd
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have nb : b ≠ 0 := fun e => ny (by rw [e,zero_smul])
  have n : B.nrd b ≠ 0 := by
    intro e
    have m := B.nrd_scalar b
    rw [e,map_zero] at m
    exact mul_ne_zero nb (by simpa using nb) m.symm
  rw [H.mul_right,H.mul,eq,← Algebra.commutes c b,mul_assoc,← B.nrd_scalar,← map_mul] at hd
  rw [← (ι).injective hd,map_mul]
  exact mul_pos pos (lt_of_le_of_ne (B.nrd_nonneg defi _ σ) ((map_ne_zero σ).mpr n).symm)

theorem large_multiple {b : F} (neg : σ a < 0) (pos : 0 < σ b) :
    ∃ t : F, 0 < σ (t^2*b + a) := by
  refine ⟨1 - a/b,?_⟩
  have h := div_neg_of_neg_of_pos neg pos
  rw [map_add,map_mul,map_pow,map_sub,map_one,map_div₀]
  have e : (1 - σ a / σ b)^2 * σ b + σ a =
      (1 - σ a / σ b + (σ a / σ b)^2) * σ b := by
    field_simp
    ring
  rw [e]
  exact mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr (by linarith)) (sq_nonneg _)) pos

end
end ACSP.Hermitian.Trace
