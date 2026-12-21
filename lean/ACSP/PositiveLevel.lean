import ACSP.SphereCharts

/-! # The unit level of a positive real quadratic form -/
namespace ACSP.TwoCharts
noncomputable section
open Metric Module
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure PositiveForm (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  q : V → ℝ
  ct : Continuous q
  pos : ∀ x, x ≠ 0 → 0 < q x
  scale : ∀ t : ℝ, ∀ x, q (t • x) = t^2 * q x

variable (A : PositiveForm V)

abbrev PositiveForm.level := {x : V // A.q x = 1}

theorem PositiveForm.nonzero (x : A.level) : x.val ≠ 0 := by
  intro h
  have e := A.scale 0 x.val
  rw [zero_smul,← h,x.property] at e
  norm_num at e

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : V ≃L[ℝ] E)
local notation "S" => sphere (0 : E) 1

theorem PositiveForm.norm_pos (x : A.level) : 0 < ‖e x.val‖ :=
  norm_pos_iff.mpr ((map_ne_zero_iff e e.injective).mpr (A.nonzero x))

theorem PositiveForm.sqrt_pos (y : S) : 0 < Real.sqrt (A.q (e.symm y.val)) :=
  Real.sqrt_pos.mpr (A.pos _ ((map_ne_zero_iff e.symm e.symm.injective).mpr
    (ne_zero_of_mem_unit_sphere y)))

def PositiveForm.radial : A.level ≃ₜ S where
  toFun x := ⟨‖e x.val‖⁻¹ • e x.val,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr
      (A.norm_pos e x)),inv_mul_cancel₀ (A.norm_pos e x).ne']⟩
  invFun y := ⟨(Real.sqrt (A.q (e.symm y.val)))⁻¹ • e.symm y.val,by
    have h := A.pos _ ((map_ne_zero_iff e.symm e.symm.injective).mpr
      (ne_zero_of_mem_unit_sphere y))
    rw [A.scale,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    rw [map_smul,e.symm_apply_apply,A.scale,x.property,mul_one,Real.sqrt_sq
      (inv_pos.mpr (A.norm_pos e x)).le,inv_inv,smul_smul,
      mul_inv_cancel₀ (A.norm_pos e x).ne',one_smul]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    rw [map_smul,e.apply_symm_apply,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (A.sqrt_pos e y)),norm_eq_of_mem_sphere y,mul_one,
      inv_inv,smul_smul,mul_inv_cancel₀ (A.sqrt_pos e y).ne',one_smul]
  continuous_toFun := by
    have c := e.continuous.comp (continuous_subtype_val (p := fun x => A.q x = 1))
    exact ((c.norm.inv₀ (fun x => (A.norm_pos e x).ne')).smul c).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun y : S => e.symm y.val) := e.symm.continuous.comp continuous_subtype_val
    exact (((A.ct.comp c).sqrt.inv₀ (fun y => (A.sqrt_pos e y).ne')).smul c).subtype_mk _

theorem PositiveForm.simply [FiniteDimensional ℝ V] (dim : 3 ≤ finrank ℝ V) :
    SimplyConnectedSpace A.level := by
  let n := finrank ℝ V - 1
  have big : 1 < n := by unfold n; omega
  let Y := EuclideanSpace ℝ (Fin (n+1))
  have size : finrank ℝ Y = n + 1 := finrank_euclideanSpace_fin
  let u : V ≃L[ℝ] Y := ContinuousLinearEquiv.ofFinrankEq (by rw [size]; unfold n; omega)
  have := sphere_simply_connected n big size
  exact (A.radial u).toHomotopyEquiv.simplyConnectedSpace

end
end ACSP.TwoCharts
