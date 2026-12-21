import ACSP.HeckePlace
import ACSP.DivisionDepth

/-!
# Normalization of the level at a division place

The factor of the level at this place is given by a bound on the
distance from one. The other factors commute with the division group.
-/
namespace ACSP.ClassSet
open Detection
noncomputable section

variable {A D : Type} [Group A] [NormedDivisionRing D]
    {v : Factor Dˣ A} {U : Subgroup A}

structure DivisionLevel (v : Factor Dˣ A) (U : Subgroup A) : Prop where
  factor : ∀ u ∈ U, v.incl (v.proj u) ∈ U
  ball : ∃ b : ℝ, ∀ x : Dˣ, v.incl x ∈ U ↔ ‖x.val - 1‖ ≤ b

namespace DivisionLevel
variable (L : DivisionLevel v U)

include L in
theorem conjugate (d : Dˣ) {u : A} (hu : u ∈ U) : (v.incl d)⁻¹ * u * v.incl d ∈ U := by
  let x := v.proj u
  have hx := L.factor u hu
  let w := (v.incl x)⁻¹ * u
  have hw : w ∈ U := U.mul_mem (U.inv_mem hx) hu
  have away : w * v.incl d = v.incl d * w := (v.apart d w (by
    unfold w x
    rw [map_mul,map_inv,v.left,inv_mul_cancel])).symm.eq
  obtain ⟨b,hb⟩ := L.ball
  have good : v.incl (d⁻¹*x*d) ∈ U := by
    rw [hb,Units.val_mul,Units.val_mul,Units.val_inv_eq_inv_val,
      show d.val⁻¹*x.val*d.val - 1 = d.val⁻¹*(x.val-1)*d.val by
        rw [mul_sub,sub_mul,mul_one,inv_mul_cancel₀ d.ne_zero],
      norm_mul,norm_mul,norm_inv,mul_comm _ ‖d.val‖,← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr d.ne_zero),one_mul]
    exact (hb x).mp hx
  have eq : (v.incl d)⁻¹ * u * v.incl d = v.incl (d⁻¹*x*d) * w := by
    rw [map_mul,map_mul,map_inv,mul_assoc _ (v.incl d) w,← away,
      ← mul_assoc,mul_assoc (v.incl d)⁻¹ (v.incl x) w]
    unfold w
    rw [mul_inv_cancel_left]
  rw [eq]
  exact U.mul_mem good hw

include L in
theorem normalizes (d : Dˣ) : v.incl d ∈ Subgroup.normalizer (U : Set A) := by
  rw [Subgroup.mem_normalizer_iff'']
  intro u
  refine ⟨L.conjugate d,fun h => ?_⟩
  simpa [mul_assoc] using L.conjugate d⁻¹ h

end DivisionLevel
end
end ACSP.ClassSet
