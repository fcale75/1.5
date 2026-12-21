import ACSP.DivisionBall
import ACSP.DivisionReduction

/-! # Continuous homomorphisms on principal units at the same residue characteristic -/
namespace ACSP.ClassSet
open IsUltrametricDist Filter Topology OddDivision
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D] {p : ℕ}

theorem power_contraction {x : D} {a : ℝ} (ha : a < 1) (hp : ‖(p : D)‖ ≤ a)
    (hx : ‖x - 1‖ ≤ a) : ‖x^p - 1‖ ≤ a * ‖x-1‖ := by
  have one := small_unit (hx.trans_lt ha)
  have step (i : ℕ) : ‖x^i - 1‖ ≤ a := by
    induction i with
    | zero => simpa using (norm_nonneg (p:D)).trans hp
    | succ i ih =>
      rw [pow_succ,← sub_add_sub_cancel (x^i*x) (x^i*1) 1,← mul_sub,mul_one]
      apply (norm_add_le_max _ _).trans
      rw [norm_mul,norm_pow,one,one_pow,one_mul]
      exact max_le hx ih
  have sum : ‖∑ i ∈ Finset.range p, (x^i-1)‖ ≤ a :=
    norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans hp) (fun i _ => step i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_one] at sum
  rw [← geom_sum_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := (norm_add_le_max _ _).trans (max_le sum hp)
  rwa [sub_add_cancel] at h

theorem principal_limit (hp : ‖(p : D)‖ < 1) {d : Dˣ} (hd : d ∈ principalUnits D) :
    Tendsto (fun n : ℕ => d ^ (p^n)) atTop (𝓝 1) := by
  let a := max ‖(p:D)‖ ‖d.val - 1‖
  have ha : a < 1 := max_lt hp hd
  have pos : 0 ≤ a := (norm_nonneg _).trans (le_max_left _ _)
  have bound (n : ℕ) : ‖d.val ^ (p^n) - 1‖ ≤ a^(n+1) := by
    induction n with
    | zero => simpa only [pow_zero,pow_one,zero_add] using (le_max_right ‖(p:D)‖ ‖d.val - 1‖)
    | succ n ih =>
      rw [pow_succ p,pow_mul,pow_succ' a]
      have le : a^(n+1) ≤ a := by
        simpa only [pow_one] using pow_le_pow_of_le_one pos ha.le (show 1 ≤ n+1 by omega)
      exact (power_contraction ha (le_max_left _ _) (ih.trans le)).trans
        (mul_le_mul_of_nonneg_left ih pos)
  apply Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff.mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Function.comp_apply,Units.val_one,Units.val_pow_eq_pow_val]
  exact squeeze_zero (fun _ => norm_nonneg _) bound
    ((tendsto_pow_atTop_nhds_zero_of_lt_one pos ha).comp (tendsto_add_atTop_nat 1))

variable {L : Type} [NormedField L] [IsUltrametricDist L] [ProperSpace L]

theorem principal_map [Fact p.Prime] (hp : ‖(p : D)‖ < 1) (hl : ‖(p : L)‖ < 1)
    (f : Dˣ →* Lˣ) (ct : Continuous f) {d : Dˣ} (hd : d ∈ principalUnits D) :
    f d ∈ principalUnits L := by
  have lim := (ct.tendsto _).comp (principal_limit hp hd)
  rw [map_one] at lim
  have near := (Units.continuous_val.tendsto _).comp lim
  obtain ⟨n,h⟩ := (near.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists
  simp only [dist_eq_norm,Function.comp_apply,map_pow,
    Units.val_one,Units.val_pow_eq_pow_val] at h
  have le : ‖(f d).val‖ ≤ 1 := by
    by_contra! lt
    have hi := one_lt_pow₀ lt (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
    rw [← norm_pow,small_unit h] at hi
    exact lt_irrefl _ hi
  obtain ⟨k,_,_,π,ker⟩ := residue_field L
  have : CharP k p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast π,ker,Subring.coe_natCast]
    exact hl)
  let x : order L := ⟨(f d).val,le⟩
  have red : π (x^(p^n) - 1) = 0 := (ker _).mpr (by
    change ‖(x^(p^n)).val - 1‖ < 1
    rw [Subring.coe_pow]
    exact h)
  have eq : π (x - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p^n)
    rw [map_sub,map_one,sub_pow_char_pow,one_pow,← map_pow,← map_one π,← map_sub]
    exact red
  exact (ker _).mp eq

end
end ACSP.ClassSet
