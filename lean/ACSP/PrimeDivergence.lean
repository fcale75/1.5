import ACSP.PrimeReciprocals

/-! # Divergence of the sum of reciprocals of prime ideal norms -/
namespace ACSP.Counting
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ideals" => Ideal (𝓞 F)


variable (F)

def smallIdeals (n : ℕ) : Finset Ideals :=
  (Ideal.finite_setOfPred_absNorm_le n).toFinset

theorem ideal_count :
    Tendsto (fun n : ℕ => ((smallIdeals F n).card : ℝ) / n)
      atTop (𝓝 (dedekindZeta_residue F)) := by
  have t := (NumberField.Ideal.tendsto_norm_le_div_atTop F).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply t.congr
  intro n
  simp only [Function.comp_apply,Nat.cast_le]
  change (Nat.card (↥{I : Ideals | Ideal.absNorm I ≤ n}) : ℝ) / n = _
  rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ (Ideal.finite_setOfPred_absNorm_le n)]
  rfl

theorem ideal_weight_diverges : ¬ Summable (weight (F := F)) := by
  intro h
  let c := dedekindZeta_residue F / 3
  have hc : 0 < c := div_pos (dedekindZeta_residue_pos F) (by norm_num)
  obtain ⟨S,tail⟩ := summable_iff_vanishing.mp h (Set.Iio c) (gt_mem_nhds hc)
  let T := insert (⊥ : Ideals) S
  have little : Tendsto (fun n : ℕ => (T.card : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have large : 2*c < dedekindZeta_residue F := by unfold c at *; linarith
  obtain ⟨n,hn,low,high⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (((ideal_count F).eventually (lt_mem_nhds large)).and (little.eventually (gt_mem_nhds hc)))).exists
  let V := smallIdeals F n
  let W := V \ T
  have small : ∑ I ∈ W, weight I < c := tail W
    (Finset.sdiff_disjoint.mono_right (Finset.subset_insert _ _))
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  have est : (W.card : ℝ) / n ≤ ∑ I ∈ W, weight I := by
    rw [div_eq_mul_inv,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro I hi
    obtain ⟨b,o⟩ := Finset.mem_sdiff.mp hi
    have ne : I ≠ ⊥ := fun e => o (Finset.mem_insert.mpr (Or.inl e))
    have pos : 0 < (I.absNorm : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ne))
    exact (inv_le_inv₀ pn pos).mpr (Nat.cast_le.mpr
      ((Ideal.finite_setOfPred_absNorm_le n).mem_toFinset.mp b))
  have le : (V.card : ℝ) / n ≤ (W.card : ℝ) / n + (T.card : ℝ) / n := by
    rw [← add_div,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_le_card_sdiff_add_card) pn.le
  exact (not_lt.mpr (le.trans (add_le_add (est.trans small.le) (le_of_lt high)))) (by
    rw [← two_mul]; exact low)

theorem prime_weight_diverges : ¬ Summable fun v : Pl => weight v.asIdeal :=
  fun h => ideal_weight_diverges F (sum_ideals_of_primes h)

end
end ACSP.Counting
