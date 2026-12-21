import ACSP.DefiniteNorm

/-!
# A common norm input for the ambient group and all ternary unitary groups

Fix the first parameter a. For each totally negative second parameter,
use the norm theorem for the definite quaternion algebra (a,b).
-/
namespace ACSP.Hermitian.QuaternionModel
open scoped Quaternion
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [Algebra F D] [StarRing D]
    {B : QuaternionModel F D}

/-- The reduced norm of (a,b) represents every totally positive nonzero element. -/
def NormForms (a : F) : Prop :=
  ∀ b : F, (∀ τ : F →+* ℝ, τ b < 0) →
    ∀ t : F, t ≠ 0 → (∀ τ : F →+* ℝ, 0 < τ t) →
      ∃ r s u v : F, (r^2 - a*s^2) - b*(u^2 - a*v^2) = t

theorem NormForms.ambient (n : NormForms B.a) (hd : B.definite) : B.NormTheorem := by
  intro t nz pos
  obtain ⟨r,s,u,v,h⟩ := n B.b (fun τ => (hd τ).2) t nz pos
  refine ⟨B.equiv.symm ⟨r,s,u,v⟩,?_⟩
  rw [nrd_formula,B.equiv.apply_symm_apply,← h]
  dsimp only
  ring

variable {a : F}
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)

theorem quad_norm_pair (r s : F) :
    ι (r^2 - a*s^2) = (⟨r,s⟩ : E) * star (⟨r,s⟩ : E) := by
  change (⟨r^2 - a*s^2,0⟩ : E) = _
  ext <;> simp <;> ring

theorem NormForms.ternary [Subsingleton (F →+* ℝ)] (n : NormForms a)
    {σ : F →+* ℝ} {d e f : F}
    (neg : σ d < 0) (pos : 0 < σ e) (last : 0 < σ f) :
    ∃ x y : E, ι d + ι e * x * star x + ι f * y * star y = 0 := by
  have ne : e ≠ 0 := by intro z; rw [z,map_zero] at pos; exact lt_irrefl _ pos
  have nd : d ≠ 0 := by intro z; rw [z,map_zero] at neg; exact lt_irrefl _ neg
  obtain ⟨r,s,u,v,h⟩ := n (-f/e) (fun τ => by
    rw [Subsingleton.elim τ σ,map_div₀,map_neg]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr last) pos) (-d/e)
    (div_ne_zero (neg_ne_zero.mpr nd) ne) (fun τ => by
      rw [Subsingleton.elim τ σ,map_div₀,map_neg]
      exact div_pos (neg_pos.mpr neg) pos)
  have key : d + e * (r^2 - a*s^2) + f * (u^2 - a*v^2) = 0 := by
    field_simp at h
    linear_combination h
  refine ⟨⟨r,s⟩,⟨u,v⟩,?_⟩
  rw [mul_assoc,mul_assoc (ι f),← quad_norm_pair,← quad_norm_pair,
    ← map_mul,← map_mul,← map_add,← map_add,key,map_zero]

end
end ACSP.Hermitian.QuaternionModel
