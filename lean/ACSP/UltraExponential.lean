import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.Normed.Field.Ultra

/-! # The local exponential in characteristic zero

For an ultrametric field with |p| < 1, the inequality v_p(n!) ≤ n
gives a positive radius of convergence. No normalization of |p| is
needed.
-/
namespace ACSP.LocalIndex
open NormedSpace Filter Topology
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    {p : ℕ} [hp : Fact p.Prime]

omit [CharZero K] in
theorem norm_coprime (small : ‖(p : K)‖ < 1) {m : ℕ} (h : ¬ p ∣ m) :
    ‖(m : K)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one _ _) ?_
  by_contra! lt
  obtain ⟨a,b,eq⟩ := (hp.out.coprime_iff_not_dvd.mpr h).isCoprime
  have e : (a : K) * p + (b : K) * m = 1 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one] using congrArg (Int.cast (R := K)) eq
  have bound (a : ℤ) (x : K) (hx : ‖x‖ < 1) : ‖(a : K) * x‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg x) (IsUltrametricDist.norm_intCast_le_one K a)).trans_lt hx
  have r := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (bound a _ small) (bound b _ lt))
  rwa [e,norm_one,lt_self_iff_false] at r

omit [CharZero K] in
theorem factorial_bound (small : ‖(p : K)‖ < 1) (n : ℕ) :
    ‖(p : K)‖ ^ n ≤ ‖(n.factorial : K)‖ := by
  obtain ⟨m,hm⟩ := pow_padicValNat_dvd (p := p) (n := n.factorial)
  have h : ¬p ∣ m := by
    intro div
    apply pow_succ_padicValNat_not_dvd (p := p) n.factorial_ne_zero
    rw [pow_succ]
    exact (mul_dvd_mul_left _ div).trans (dvd_of_eq hm.symm)
  conv_rhs => rw [hm,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,norm_coprime small h,mul_one]
  exact pow_le_pow_of_le_one (norm_nonneg _) small.le (padicValNat_factorial_le p n)

theorem radius_pos (small : ‖(p : K)‖ < 1) : 0 < (expSeries K K).radius := by
  have pos : 0 < ‖(p : K)‖₊ := nnnorm_pos.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  apply (ENNReal.coe_pos.mpr pos).trans_le
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro n
  rw [expSeries_eq_ofScalars,FormalMultilinearSeries.ofScalars_norm,norm_inv]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero))).mpr
    (by rw [mul_one]; exact factorial_bound small n)

variable [CompleteSpace K]

theorem exponential (small : ‖(p : K)‖ < 1) :
    map (exp : K → K) (𝓝 0) = 𝓝 1 ∧
    ∃ V ∈ 𝓝 (0 : K), Set.InjOn exp V ∧ V ⊆ Metric.eball 0 (expSeries K K).radius ∧
      ∀ x ∈ V, ‖exp x‖ = 1 := by
  have h := radius_pos small
  have d : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl K K).toContinuousLinearMap 0 :=
    hasStrictFDerivAt_exp_zero_of_radius_pos h
  let e := d.toOpenPartialHomeomorph _
  have near : ∀ᶠ x : K in 𝓝 0, ‖exp x‖ = 1 := by
    have ball := d.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (exp (0:K)) zero_lt_one)
    filter_upwards [ball] with x hx
    change dist (exp x) (exp (0:K)) < 1 at hx
    rw [exp_zero,dist_eq_norm] at hx
    have lo := IsUltrametricDist.norm_add_le_max (1 - exp x) (exp x)
    rw [sub_add_cancel,norm_one,norm_sub_rev] at lo
    have hi := IsUltrametricDist.norm_add_le_max (exp x - 1) 1
    rw [sub_add_cancel,norm_one] at hi
    exact le_antisymm (hi.trans (max_le hx.le le_rfl)) ((le_max_iff.mp lo).resolve_left hx.not_ge)
  refine ⟨by simpa using d.map_nhds_eq_of_equiv,
    e.source ∩ (Metric.eball 0 (expSeries K K).radius ∩ {x | ‖exp x‖ = 1}),
    inter_mem (e.open_source.mem_nhds d.mem_toOpenPartialHomeomorph_source)
      (inter_mem (Metric.eball_mem_nhds _ h) near),e.injOn.mono Set.inter_subset_left,
      fun _ hx => hx.2.1,fun _ hx => hx.2.2⟩

end
end ACSP.LocalIndex
