import ACSP.WhittakerGelfand

/-! # Scaling the congruence group to approximate the upper unipotent -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist Topology Filter Gelfand
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {P : Type} [NontriviallyNormedField P] [IsUltrametricDist P]
local notation "G" => GL (Fin 2) P
local notation "M" => Matrix (Fin 2) (Fin 2) P
variable {r : Pˣ}
variable {ψ : P →+ Additive ℂˣ}
    (integral : ∀ a, ‖a‖ ≤ 1 → ψ a = 0) (small : ‖r.val‖ < 1)

def scaleGL (r : Pˣ) : G := torus (r^2)⁻¹ 1

omit [IsUltrametricDist P] in
theorem scaleGL_inv (r : Pˣ) : (scaleGL r)⁻¹ = torus (r^2) 1 := by
  apply inv_eq_of_mul_eq_one_right
  unfold scaleGL
  rw [torus_mul,inv_mul_cancel,one_mul]
  apply Units.ext
  rw [torus_val,Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

omit [IsUltrametricDist P] in
theorem scale_formula (r : Pˣ) (u : G) (nz : u.val 1 1 ≠ 0) :
    (upper (-(u.val 0 1 / u.val 1 1 / r.val^2)) * (scaleGL r * u * (scaleGL r)⁻¹)).val =
      !![u.val 0 0 - (u.val 0 1/u.val 1 1)*u.val 1 0,0;r.val^2*u.val 1 0,u.val 1 1] := by
  rw [scaleGL_inv]
  have := r.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleGL,torus_val,upper,Matrix.mul_apply,Matrix.vecMul,dotProduct,
      Fin.sum_univ_two,Units.val_inv_eq_inv_val] <;> (try field_simp) <;> ring

theorem scale_factor (u : depth r small) :
    ∃ (a : P) (k : G), k ∈ depth r small ∧
      scaleGL r * u.val * (scaleGL r)⁻¹ = upper a * k ∧
      (ψ a).toMul = depthChar integral small u := by
  obtain ⟨ha,hb,hc,hd⟩ := depth_entries.mp u.property
  have unit := unit_of_near (hd.trans_lt small)
  have nz : u.val.val 1 1 ≠ 0 := norm_pos_iff.mp (by rw [unit]; exact zero_lt_one)
  let q := u.val.val 0 1/u.val.val 1 1
  have hq : ‖q‖ ≤ ‖r.val‖ := by rwa [show ‖q‖ = ‖u.val.val 0 1‖ by
    unfold q
    rw [norm_div,unit,div_one]]
  let a := q / r.val^2
  refine ⟨a,upper (-a) * (scaleGL r * u.val * (scaleGL r)⁻¹),?_,?_,?_⟩
  · apply depth_entries.mpr
    rw [scale_formula r u.val nz]
    have prod : ‖q * u.val.val 1 0‖ ≤ ‖r.val‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hq.trans small.le)).trans hc
    have b : ‖r.val^2 * u.val.val 1 0‖ ≤ ‖r.val‖ := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) small.le)).trans hc
    refine ⟨?_,by simp,b,hd⟩
    change ‖u.val.val 0 0 - q*u.val.val 1 0 - 1‖ ≤ _
    rw [sub_right_comm]
    rw [sub_eq_add_neg _ (q * _)]
    exact (norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))
  · rw [← mul_assoc,← upper_add,add_neg_cancel,upper_zero,one_mul]
  apply congrArg Additive.toMul
  apply divide_equal integral
  have e : q - u.val.val 0 1 = q*(1-u.val.val 1 1) := by
    rw [mul_sub,mul_one,show q * u.val.val 1 1 = u.val.val 0 1 from div_mul_cancel₀ _ nz]
  change ‖q - u.val.val 0 1‖ ≤ _
  rw [e,norm_mul,norm_sub_rev,sq]
  exact mul_le_mul hq hd (norm_nonneg _) (norm_nonneg _)

end
end ACSP.ClassSet.Kirillov
