import ACSP.NormAtPlace

/-! # The valuation ring in an algebraic extension of a local field

An embedding continuous on the base is continuous on every finite
subextension. The powers of an integral element lie in a compact ball
in a single such extension. Their images therefore have bounded norm.
-/
namespace ACSP.LocalIndex
open Topology Filter IntermediateField LocalInertia
noncomputable section
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
variable {K T : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
    [NormedField T]
local notation "Ω" => AlgebraicClosure K

theorem integral_image (j : Ω →+* T) (ct : Continuous (j.comp (algebraMap K Ω))) (x : Ω)
    (hx : ‖x‖ ≤ 1) : ‖j x‖ ≤ 1 := by
  let _ : NormedAlgebra K Ω := spectralNorm.normedAlgebra K Ω
  let _ : Algebra K T := (j.comp (algebraMap K Ω)).toAlgebra
  have : ContinuousSMul K T := by
    constructor
    simp only [Algebra.smul_def]
    exact (ct.comp continuous_fst).mul continuous_snd
  let M := IntermediateField.adjoin K {x}
  have : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  have : ProperSpace M := FiniteDimensional.proper K M
  let f : M →ₐ[K] T := { j.comp M.val.toRingHom with commutes' := fun _ => rfl }
  have cont : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : M) 1).bddAbove_image cont.norm.continuousOn
  by_contra! ht
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ht).eventually (eventually_gt_atTop B)).exists
  let y : M := ⟨x,mem_adjoin_simple_self K x⟩
  apply hn.not_ge
  apply hB
  refine ⟨y^n,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  change ‖f (y ^ n)‖ = _
  rw [map_pow,norm_pow]
  rfl

theorem reflect_small (j : Ω →+* T) (ct : Continuous (j.comp (algebraMap K Ω))) (x : Ω)
    (hx : ‖j x‖ < 1) : ‖x‖ < 1 := by
  by_contra! h
  have hi := integral_image j ct x⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)
  rw [map_inv₀,norm_inv] at hi
  have ne := (map_ne_zero_iff j j.injective).mpr (norm_pos_iff.mp (zero_lt_one.trans_le h))
  exact hx.not_ge ((inv_le_one₀ (norm_pos_iff.mpr ne)).mp hi)

end
end ACSP.LocalIndex
