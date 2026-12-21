import ACSP.DegreeOneLocal
import ACSP.PrimeReciprocals
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Analysis.PSeries

/-! # The number of primes above a rational prime and finite exclusions -/
namespace ACSP.Counting
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ideals" => Ideal (𝓞 F)
open ACSP.Arithmetic.FiniteIsometries ACSP.Arithmetic.FiniteIsometries.AtOdd


theorem over_bound {p : ℕ} (T : Finset Pl) (over : ∀ v ∈ T, below v = p) :
    T.card ≤ Module.finrank ℤ (𝓞 F) := by
  rcases T.eq_empty_or_nonempty with e|⟨v,hv⟩
  · simp [e]
  have he := over v hv
  subst p
  let P := rationalPrime v
  have nz : ((below v : ℕ):ℤ) ≠ 0 := by exact_mod_cast (below_prime v).ne_zero
  have pp : P.IsPrime := (Ideal.span_singleton_prime nz).mpr
    (Nat.prime_iff_prime_int.mp (below_prime v))
  have pm : P.IsMaximal := pp.isMaximal (by simp [P,rationalPrime,(below_prime v).ne_zero])
  let S := P.primesOver (𝓞 F)
  have maps : ∀ w : Pl, w ∈ T → w.asIdeal ∈ S := by
    intro w hw
    have eq : P = rationalPrime w := by simp [P,rationalPrime,over w hw]
    exact ⟨w.isPrime,eq.symm ▸ liesOver w⟩
  have le : T.card ≤ Fintype.card S := by
    rw [← (IsDedekindDomain.primesOver_finite P (𝓞 F)).card_toFinset]
    apply Finset.card_le_card_of_injOn HeightOneSpectrum.asIdeal _ HeightOneSpectrum.asIdeal_injective.injOn
    exact fun w hw => (Set.Finite.mem_toFinset _).mpr (maps w hw)
  refine le.trans ?_
  rw [← Ideal.sum_ramification_inertia_eq_finrank P,← Finset.card_univ,Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun q _ => ?_
  have : q.val.IsPrime := q.property.1
  exact Nat.mul_pos (q.val.ramificationIdx_pos ℤ) (q.val.inertiaDeg_pos ℤ)

theorem unramified_almost : ∀ᶠ v : Pl in cofinite, v.asIdeal.ramificationIdx ℤ = 1 := by
  have ne : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  filter_upwards [(Ideal.finite_factors ne).compl_mem_cofinite] with v hv
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := not_dvd_differentIdeal_iff.mp hv
  exact v.asIdeal.ramificationIdx_eq_one ℤ

theorem avoids_almost {S : Set ℕ} (fin : S.Finite) :
    ∀ᶠ v : Pl in cofinite, below v ∉ S := by
  induction S, fin using Set.Finite.induction_on with
  | empty => simp
  | @insert p S _ _ ih =>
    by_cases e : p = 0
    · filter_upwards [ih] with v hv
      exact fun h => (Set.mem_insert_iff.mp h).elim (fun a => (below_prime v).ne_zero (a.trans e)) hv
    have ne : Ideal.span {(p : 𝓞 F)} ≠ 0 := by simp [e]
    filter_upwards [ih,(Ideal.finite_factors ne).compl_mem_cofinite] with v hv out
    intro h
    rcases Set.mem_insert_iff.mp h with e|h'
    · apply out
      change v.asIdeal ∣ Ideal.span {(p : 𝓞 F)}
      rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,← e]
      exact below_mem v
    exact hv h'

end
end ACSP.Counting
