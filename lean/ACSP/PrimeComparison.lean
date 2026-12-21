import ACSP.PrimeSummation

/-! # A set of primes of positive lower density has divergent reciprocal sum -/
namespace ACSP.Counting
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ideals" => Ideal (𝓞 F)


theorem mem_bounded (n : ℕ) (v : Pl) : v ∈ bounded F n ↔ v.asIdeal.absNorm ≤ n :=
  (bounded_finite F n).mem_toFinset

theorem count_to_weight {A : Set (HeightOneSpectrum (𝓞 F))} {c : ℝ} (hc : 0 < c)
    {m : ℕ} (lo : ∀ k ≥ m, c * (byNorm F).total k ≤ (byNorm F).count k A)
    (T : Finset Pl) :
    ∃ U : Finset Pl, (∀ v ∈ U, v ∈ A) ∧
      c * ∑ v ∈ T \ bounded F m, weight v.asIdeal ≤ ∑ v ∈ U, weight v.asIdeal := by
  let n := T.sup (fun v => v.asIdeal.absNorm)
  let U := (bounded F n).filter (· ∈ A)
  refine ⟨U,fun _ hv => (Finset.mem_filter.mp hv).2,weighted_count (n := n) ?_ ?_ ?_⟩
  · exact fun v hv => Finset.le_sup (f := fun w => w.asIdeal.absNorm) (Finset.mem_sdiff.mp hv).1
  · exact fun v hv => (mem_bounded _ _).mp (Finset.mem_filter.mp hv).1
  intro k hk
  by_cases e : m ≤ k
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) ((lo k e).trans ?_)
    · apply Nat.cast_le.mpr
      apply Finset.card_le_card
      exact fun v hv => (mem_bounded _ _).mpr (Finset.mem_filter.mp hv).2
    · apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro v hv
      obtain ⟨b,a⟩ := Finset.mem_filter.mp hv
      have p := (mem_bounded _ _).mp b
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_bounded _ _).mpr (p.trans hk),a⟩,p⟩
  · have eq : ((T \ bounded F m).filter fun v => v.asIdeal.absNorm ≤ k) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨b,p⟩ := Finset.mem_filter.mp hv
      exact (Finset.mem_sdiff.mp b).2 ((mem_bounded _ _).mpr (p.trans (le_of_not_ge e)))
    unfold upto
    rw [eq,Finset.card_empty,Nat.cast_zero,mul_zero]
    exact Nat.cast_nonneg _

theorem lower_density_diverges {A : Set (HeightOneSpectrum (𝓞 F))} {c : ℝ} (hc : 0 < c)
    (lo : ∀ᶠ k in atTop, c * (byNorm F).total k ≤ (byNorm F).count k A)
    {M : ℝ} (bd : ∀ T : Finset Pl, (∀ v ∈ T, v ∈ A) → ∑ v ∈ T, weight v.asIdeal ≤ M) :
    False := by
  obtain ⟨m,h⟩ := eventually_atTop.mp lo
  apply prime_weight_diverges F
  refine summable_of_sum_le (c := M/c + ∑ v ∈ bounded F m, weight v.asIdeal)
    (fun v => weight_nonneg _) (fun T => ?_)
  obtain ⟨U,sub,le⟩ := count_to_weight hc h T
  have inc : T ⊆ (T \ bounded F m) ∪ bounded F m := fun v hv => by simp [hv]
  refine (Finset.sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => weight_nonneg _)).trans ?_
  rw [Finset.sum_union Finset.sdiff_disjoint]
  refine add_le_add_left ((le_div_iff₀ hc).mpr ?_) _
  rw [mul_comm]
  exact le.trans (bd U sub)

end
end ACSP.Counting
