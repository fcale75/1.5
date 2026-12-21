import ACSP.CyclotomicContribution

/-! # Comparison with the prime sum in the cyclotomic extension -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "X" => DirichletCharacter ℂ p

open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
variable {L : Type} [Field L] [NumberField L] [Algebra K L]
local notation "Pr" => HeightOneSpectrum (𝓞 L)

theorem compare_good (degree : Module.finrank K L = p-1)
    {ζ : L} (root : IsPrimitiveRoot ζ p) {s : ℝ} (hs : 1 < s)
    (T : Finset Pr) (good : ∀ w ∈ T, degreeOne w ∧ p < below w) :
    ∑ w ∈ T, mass s w.asIdeal ≤ ∑ χ : X, primePart (normChar K χ) s := by
  let f := fun w : Pr => w.under (𝓞 K)
  let U := T.image f
  have sub (w : Pr) (h : w ∈ T) : f w ∈ U := Finset.mem_image_of_mem _ h
  have sum := sum_contribution K p hs
  apply le_trans _ (sum.tsum_eq ▸ sum.summable.sum_le_tsum U
    (fun v _ => contribution_nonneg s v) : ∑ v ∈ U, contribution p s v ≤ _)
  rw [← Finset.sum_fiberwise_of_maps_to sub]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  let V := T.filter (fun u => f u = f w)
  have ge : V.card ≤ p-1 := (over_degree (f w) V (fun u hu =>
    (Finset.mem_filter.mp hu).2)).trans_eq degree
  have eq (u : Pr) (hu : u ∈ V) : mass s u.asIdeal = mass s (f w).asIdeal := by
    obtain ⟨ht,e⟩ := Finset.mem_filter.mp hu
    rw [mass,mass,← e]
    exact congrArg (fun n : ℕ => (n:ℝ)^(-s)) (degree_one_norm K u (good u ht).1).symm
  have norm : ((f w).asIdeal.absNorm : ZMod p) = 1 := by
    unfold f
    rw [degree_one_norm K w (good w hw).1]
    exact cyclo_degree_one hp.out.ne_zero root w (good w hw).1 (good w hw).2
  rw [contribution_split _ _ norm,Finset.sum_congr (s₂ := V) rfl eq,
    Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ge) (mass_nonneg _ _)

/-- Up to a bounded contribution from the exceptional primes, the prime
terms upstairs are bounded by the sum over the twists downstairs. -/
theorem compare_primes (degree : Module.finrank K L = p-1)
    {ζ : L} (root : IsPrimitiveRoot ζ p) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s →
      primes L s ≤ B + ∑ χ : X, primePart (normChar K χ) s := by
  obtain ⟨M,h⟩ := Counting.outside_degree_one (F := L) (Set.finite_Iic p)
  refine ⟨M,fun s hs => ?_⟩
  apply le_of_tendsto (mass_primes L hs).hasSum
  refine Eventually.of_forall fun T => ?_
  let Q := fun w : Pr => degreeOne w ∧ below w ∉ Set.Iic p
  rw [← Finset.sum_filter_add_sum_filter_not T Q,add_comm]
  refine add_le_add ?_ (compare_good degree root hs _ (fun w hw => ?_))
  · refine (Finset.sum_le_sum (fun w _ => prime_le hs.le w)).trans (h _ ?_)
    exact fun w hw => (Finset.mem_filter.mp hw).2
  · have a : Q w := (Finset.mem_filter.mp hw).2
    exact ⟨a.1,lt_of_not_ge a.2⟩

end
end ACSP.PrimeSeries
