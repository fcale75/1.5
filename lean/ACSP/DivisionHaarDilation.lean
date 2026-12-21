import ACSP.DivisionResidueVolume

/-! # The additive volume character of the quaternion group -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero IsLocalRing
open scoped Pointwise NNReal ENNReal
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "kᵥ" => ResidueField (v.adicCompletionIntegers F)
local notation "qv" => v.asIdeal.absNorm
local notation "scalar" => Units.map (RingHom.toMonoidHom (algebraMap (v.adicCompletion F) A))
variable (norm : ∀ x, ‖x‖ = C.absolute x) [ProperSpace A]

include norm in
theorem uniformizer_dilation (π : Kᵥˣ) (hp : Valued.v π.val = exp (-1 : ℤ)) :
    distribHaarChar A (scalar π) = ((qv : ℝ≥0)⁻¹)^4 := by
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  let μ := Measure.addHaar (G := A)
  obtain ⟨op,cp⟩ := orderBox_topology C norm
  have mem : (0:A) ∈ orderBox C := by
    intro i
    rw [map_zero,Pi.zero_apply]
    exact (Oᵥ).toSubring.zero_mem
  apply distribHaarChar_eq_of_measure_smul_eq_mul (op.measure_pos μ ⟨_,mem⟩).ne'
    cp.measure_lt_top.ne
  have nz : (qv : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  rw [volume_split C norm μ π hp,ENNReal.coe_pow,ENNReal.coe_inv,ENNReal.coe_natCast,
    ← mul_assoc,← mul_pow,ENNReal.inv_mul_cancel nz (by finiteness),one_pow,one_mul]
  exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)

omit [StarRing A] in
theorem same_dilation (a b : Aˣ) (h : ‖a.val‖ = ‖b.val‖) :
    distribHaarChar A a = distribHaarChar A b := by
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  let μ := Measure.addHaar (G := A)
  let U := Metric.closedBall (0 : A) 1
  have nz : μ U ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr (show (0:ℝ) < 1 from zero_lt_one)))
    (measure_mono (Metric.ball_subset_closedBall)))
  have fin : μ U ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have eq : a • U = b • U := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_smul_set_iff_inv_smul_mem]
    change a.inv * y ∈ U ↔ b.inv * y ∈ U
    simp only [U,Metric.mem_closedBall,dist_zero_right,norm_mul,
      show a.inv = a.val⁻¹ from Units.val_inv_eq_inv_val a,
      show b.inv = b.val⁻¹ from Units.val_inv_eq_inv_val b,norm_inv,h]
  apply ENNReal.coe_injective
  rw [distribHaarChar_eq_div nz fin,distribHaarChar_eq_div nz fin,eq]

end
end ACSP.OddDivision
