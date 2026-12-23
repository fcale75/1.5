import ACSP.WhittakerDepth

/-! # The character on a principal congruence subgroup -/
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

omit [IsUltrametricDist P] in
include integral in
theorem divide_equal {a b : P} (h : ‖a-b‖ ≤ ‖r.val‖^2) :
    ψ (a/r.val^2) = ψ (b/r.val^2) := by
  apply sub_eq_zero.mp
  rw [← map_sub,← sub_div]
  apply integral
  rw [norm_div,norm_pow,div_le_one (pow_pos (norm_pos_iff.mpr r.ne_zero) _)]
  exact h

def depthChar (integral : ∀ a, ‖a‖ ≤ 1 → ψ a = 0) (small : ‖r.val‖ < 1) :
    depth r small →* ℂˣ where
  toFun u := (ψ (u.val.val 0 1 / r.val^2)).toMul
  map_one' := by simp
  map_mul' u v := by
    let a := u.val.val
    let b := v.val.val
    have h : ‖(a*b) 0 1 - (a 0 1 + b 0 1)‖ ≤ ‖r.val‖^2 := by
      have e : (a*b) 0 1 - (a 0 1 + b 0 1) = ((a-1)*(b-1)) 0 1 := by
        simp only [sub_mul,mul_sub,mul_one,one_mul,Matrix.sub_apply]
        simp
        ring
      rw [e,sq]
      exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans
        ((matrix_bound _ _).trans (mul_le_mul u.property v.property (norm_nonneg _) (norm_nonneg _)))
    exact congrArg Additive.toMul ((divide_equal integral h).trans
      (by rw [add_div,map_add]; rfl))

theorem depthChar_lc : IsLocallyConstant (depthChar integral small) := by
  apply IsLocallyConstant.comp _ Additive.toMul
  apply (char_lc integral).comp_continuous
  change Continuous (fun u : depth r small => u.val.val 0 1 / r.val^2)
  fun_prop

end
end ACSP.ClassSet.Kirillov
