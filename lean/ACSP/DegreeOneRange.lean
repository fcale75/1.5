import ACSP.ParityRationalPrime

/-! # A p-adic field with dense rational integers in its unit ball -/
namespace ACSP.Arithmetic.FiniteIsometries.AtOdd
open Filter Topology
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [CharZero K]
  [Algebra ℚ_[p] K] [ContinuousSMul ℚ_[p] K]

theorem onto_of_digits (decay : ‖(p : K)‖ < 1)
    (digits : ∀ n : ℕ, ∀ x : K, ‖x‖ ≤ 1 → ∃ a : ℕ, ‖x - a‖ ≤ ‖(p : K)‖^n) :
    Function.Surjective (algebraMap ℚ_[p] K) := by
  have ball (x : K) (hx : ‖x‖ ≤ 1) : ∃ a : ℚ_[p], algebraMap ℚ_[p] K a = x := by
    let L := LinearMap.range (Algebra.linearMap ℚ_[p] K)
    change x ∈ (L : Set K)
    rw [← L.closed_of_finiteDimensional.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε decay
    obtain ⟨a,ha⟩ := digits n x hx
    exact ⟨(a : K),⟨(a : ℚ_[p]),map_natCast (algebraMap ℚ_[p] K) a⟩,
      by rw [dist_eq_norm]; exact ha.trans_lt hn⟩
  intro x
  have tends : Tendsto (fun n : ℕ => (p : K)^n * x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one decay).mul_const x
  obtain ⟨n,hn⟩ := (tends.norm.eventually (gt_mem_nhds
    (show ‖(0 : K)‖ < 1 by simp))).exists
  obtain ⟨a,ha⟩ := ball _ (le_of_lt hn)
  refine ⟨a / (p : ℚ_[p])^n,?_⟩
  rw [map_div₀,map_pow,map_natCast,ha,mul_comm,mul_div_cancel_right₀]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)

omit [CharZero K] in
theorem padic_equiv (ont : Function.Surjective (algebraMap ℚ_[p] K)) :
    ∃ e : K ≃+* ℚ_[p], Continuous e ∧ Continuous e.symm := by
  have bij := And.intro (algebraMap ℚ_[p] K).injective ont
  let e := RingEquiv.ofBijective (algebraMap ℚ_[p] K) bij
  let f := (LinearEquiv.ofBijective (Algebra.linearMap ℚ_[p] K) bij).toContinuousLinearEquiv
  have eq : ⇑e.symm = ⇑f.symm := by
    funext x
    apply e.injective
    rw [e.apply_symm_apply]
    exact (f.apply_symm_apply x).symm
  exact ⟨e.symm,eq.symm ▸ f.symm.continuous,f.continuous⟩

end
end ACSP.Arithmetic.FiniteIsometries.AtOdd
