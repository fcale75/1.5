import ACSP.DihedralAuxiliaryChart

/-! # The order is dense in the full integral matrix ring -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D]
    {r : ℕ} {A : AuxiliaryOrder D r} [Fact A.p.Prime]
namespace AuxiliaryOrder.IntegralSplit
variable (T : IntegralSplit A)
local notation "M" => Matrix (Fin 2) (Fin 2) ℤ_[A.p]

theorem approximate (X : M) (n : ℕ) : ∃ s : A.S, ∃ Y : M, X - T.matrix s = (A.p^n) • Y := by
  induction n generalizing X with
  | zero => exact ⟨0,X,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := T.onto (PadicInt.toZMod.mapMatrix X)
    have h : PadicInt.toZMod.mapMatrix (X - T.matrix s) = 0 := by
      rw [map_sub,sub_eq_zero]; exact hs.symm
    obtain ⟨Y,hy⟩ := matrix_divisible _ h
    obtain ⟨t,Z,hz⟩ := ih Y
    refine ⟨s + A.p • t,Z,?_⟩
    rw [map_add,map_nsmul,← sub_sub,hy,← smul_sub,hz,smul_smul,pow_succ']

theorem dense : DenseRange T.matrix := by
  intro X
  choose s Y e using T.approximate X
  have small : ‖(A.p : ℤ_[A.p])‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd]
  have h : Filter.Tendsto (fun n => T.matrix (s n)) Filter.atTop (nhds X) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small).eventually
      (gt_mem_nhds pos)] with n hn
    rw [dist_comm,dist_eq_norm,← Matrix.sub_apply,e,Matrix.smul_apply,nsmul_eq_mul,
      Nat.cast_pow,norm_mul,norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
      (PadicInt.norm_le_one (Y n i j))) hn
  exact mem_closure_of_tendsto h (Filter.Eventually.of_forall fun n => ⟨s n,rfl⟩)

end AuxiliaryOrder.IntegralSplit
end
end ACSP.Hermitian.Orders
