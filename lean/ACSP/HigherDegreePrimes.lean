import ACSP.PrimeFibers

/-! # Summable reciprocals outside a cofinite set of degree-one primes -/
namespace ACSP.Counting
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ideals" => Ideal (𝓞 F)
open ACSP.Arithmetic.FiniteIsometries ACSP.Arithmetic.FiniteIsometries.AtOdd


theorem inverse_square (v : Pl) (hf : v.asIdeal.inertiaDeg ℤ ≠ 1) :
    weight v.asIdeal ≤ ((below v : ℝ) ^ 2)⁻¹ := by
  have pos := v.asIdeal.inertiaDeg_pos ℤ
  have hp : 0 < (below v : ℝ) := Nat.cast_pos.mpr (below_prime v).pos
  have h : below v ^ 2 ≤ below v ^ v.asIdeal.inertiaDeg ℤ :=
    Nat.pow_le_pow_right (below_prime v).pos (by omega)
  rw [weight,norm_prime,Nat.cast_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast h)

theorem higher_bound (T : Finset Pl) (bad : ∀ v ∈ T, v.asIdeal.inertiaDeg ℤ ≠ 1) :
    ∑ v ∈ T, weight v.asIdeal ≤
      Module.finrank ℤ (𝓞 F) * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ := by
  let P := T.image below
  have map : ∀ v ∈ T, below v ∈ P := fun v hv => Finset.mem_image_of_mem _ hv
  have sum : Summable (fun n : ℕ => ((n : ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum.sum_le_tsum P (fun _ _ => by positivity)) (Nat.cast_nonneg _))
  rw [← Finset.sum_fiberwise_of_maps_to map,Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  let V := T.filter fun v => below v = p
  have over : ∀ v ∈ V, below v = p := fun _ h => (Finset.mem_filter.mp h).2
  have bound : ∑ v ∈ V, weight v.asIdeal ≤ ∑ _v ∈ V, ((p : ℝ)^2)⁻¹ := by
    apply Finset.sum_le_sum
    intro v hv
    rw [← over v hv]
    exact inverse_square v (bad v (Finset.mem_filter.mp hv).1)
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (over_bound V over)) (by positivity))

theorem outside_degree_one {S : Set ℕ} (fin : S.Finite) :
    ∃ M : ℝ, ∀ T : Finset Pl, (∀ v ∈ T, ¬ (degreeOne v ∧ below v ∉ S)) →
      ∑ v ∈ T, weight v.asIdeal ≤ M := by
  have exc := (unramified_almost (F := F)).and (avoids_almost (fin.insert 2))
  let E := (mem_cofinite.mp exc).toFinset
  refine ⟨Module.finrank ℤ (𝓞 F) * (∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹) +
    ∑ v ∈ E, weight v.asIdeal,fun T bad => ?_⟩
  have sub : T ⊆ (T \ E) ∪ E := fun v hv => by simp [hv]
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => weight_nonneg _)).trans ?_
  rw [Finset.sum_union Finset.sdiff_disjoint]
  apply add_le_add_left
  apply higher_bound
  intro v hv f
  obtain ⟨h,out⟩ := Finset.mem_sdiff.mp hv
  have good := not_not.mp (mt (mem_cofinite.mp exc).mem_toFinset.mpr out)
  exact bad v h ⟨(degree_one_iff v).mpr ⟨good.1,f,fun e => good.2 (Or.inl e)⟩,
    fun s => good.2 (Or.inr s)⟩

end
end ACSP.Counting
