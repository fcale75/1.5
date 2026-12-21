import ACSP.PrimeSelection

/-! # Deleting ramified primes and primes of higher degree -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "X" => DirichletCharacter ℂ p

open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd Counting

def excluded (S : Set ℕ) (v : Pl) : ℝ :=
  if degreeOne v ∧ below v ∉ S then 0 else weight v.asIdeal

theorem excluded_summable (K : Type) [Field K] [NumberField K] {S : Set ℕ}
    (fin : S.Finite) : Summable (excluded (K := K) S) := by
  obtain ⟨M,h⟩ := outside_degree_one (F := K) fin
  apply summable_of_sum_le (c := M)
  · intro v
    simp only [Pi.zero_apply,excluded]
    split
    · exact le_rfl
    exact weight_nonneg _
  intro T
  let U := T.filter (fun v => ¬(degreeOne v ∧ below v ∉ S))
  have eq : ∑ v ∈ T, excluded S v = ∑ v ∈ U, weight v.asIdeal := by
    unfold U
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by simp only [excluded,ite_not]
  rw [eq]
  exact h _ (fun _ hv => (Finset.mem_filter.mp hv).2)

/-- If no permitted prime has norm c, the selected sum tends to zero.
The higher residue degrees have summable reciprocal norms. -/
theorem no_primes_limit {a : ℝ} (ha : 1 < a) {S : Set ℕ} (fin : S.Finite) (mem : p ∈ S)
    (c : (ZMod p)ˣ)
    (none : ∀ v : Pl, degreeOne v → below v ∉ S → c.val ≠ (below v : ZMod p)) :
    Tendsto (selected K c a) (𝓝[>] 1) (𝓝 0) := by
  let f := fun (s : ℝ) (v : Pl) => select c v * (delta s (shift a s) v : ℂ)
  have lim (v : Pl) : Tendsto (fun s => f s v) (𝓝[>] 1) (𝓝 0) := by
    simpa [f] using (delta_limit ha v).ofReal.const_mul (select c v)
  have su := (excluded_summable K fin).mul_left (Fintype.card X : ℝ)
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) su lim (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    intro v
    change ‖select c v * _‖ ≤ _ * excluded S v
    unfold excluded
    split
    · next h =>
        have unit : IsUnit (below v : ZMod p) :=
          (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_primes (below_prime v) hp.out).mpr
            (fun e => h.2 (e.symm ▸ mem)))
        have zero : select c v = 0 := by
          apply select_zero
          · rwa [norm_prime,h.1.2.1,pow_one]
          · rw [norm_prime,h.1.2.1,pow_one]
            exact none v h.1 h.2
        simp [zero]
    · have d : 0 ≤ delta s (shift a s) v := sub_nonneg.mpr (decreasing (shift_gt ha hs).le v)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg d]
      exact mul_le_mul (select_bound c v)
        ((sub_le_self _ (mass_nonneg _ _)).trans (prime_le (le_of_lt hs) v)) d (Nat.cast_nonneg _))
  simpa only [tsum_zero] using! h

end
end ACSP.PrimeSeries
