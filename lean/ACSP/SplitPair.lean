import ACSP.SplitPrimeDistinct
import ACSP.ParityAtCompletion

/-! # The two primes in the quadratic extension exhaust the split fibre -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
noncomputable section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F
local notation "ι" => algebraMap (𝓞 L) L
attribute [local instance] Hermitian.PrimeTopology.charZero

open PrimeGenerator Arithmetic.FiniteIsometries
namespace SplitPlaces
variable [Algebra F L] {t : HeightOneSpectrum (𝓞 F)} {p : ℕ} [Fact p.Prime]
local notation "Pr" => HeightOneSpectrum (𝓞 L)
local notation "Pl" => HeightOneSpectrum (𝓞 F)


omit [NumberField F] in
theorem pair (σ : L ≃+* L)
    (norm : ∀ x : 𝓞 L, ∃ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 L) b = x * RingOfIntegers.mapRingEquiv σ x)
    {q w : Pr} (eq : q.under (𝓞 F) = w.under (𝓞 F)) :
    q = w ∨ q = conjugatePrime σ w := by
  have either (x : 𝓞 L) (hx : x ∈ q.asIdeal) :
      x ∈ w.asIdeal ∨ x ∈ (conjugatePrime σ w).asIdeal := by
    obtain ⟨b,hb⟩ := norm x
    have m : b ∈ (q.under (𝓞 F)).asIdeal := by
      change algebraMap (𝓞 F) (𝓞 L) b ∈ q.asIdeal
      rw [hb]
      exact Ideal.mul_mem_right _ _ hx
    rw [eq] at m
    change algebraMap (𝓞 F) (𝓞 L) b ∈ w.asIdeal at m
    rw [hb] at m
    exact w.isPrime.mem_or_mem m
  have le : q.asIdeal ≤ w.asIdeal ∨ q.asIdeal ≤ (conjugatePrime σ w).asIdeal := by
    by_cases h : q.asIdeal ≤ w.asIdeal
    · exact Or.inl h
    obtain ⟨x,hx,nx⟩ := Set.not_subset.mp h
    change x ∉ w.asIdeal at nx
    have mx := (either x hx).resolve_left nx
    right
    intro y hy
    by_contra ny
    have my := (either y hy).resolve_right ny
    rcases either (x+y) (q.asIdeal.add_mem hx hy) with a|a
    · exact nx (by simpa only [add_sub_cancel_right] using w.asIdeal.sub_mem a my)
    · exact ny (by simpa only [add_sub_cancel_left] using (conjugatePrime σ w).asIdeal.sub_mem a mx)
  exact le.imp (fun h => HeightOneSpectrum.ext (q.isMaximal.eq_of_le w.isPrime.ne_top h))
    (fun h => HeightOneSpectrum.ext (q.isMaximal.eq_of_le (conjugatePrime σ w).isPrime.ne_top h))

theorem under_embedding (φ : L →+* ℚ_[p]) (e : t.adicCompletion F ≃+* ℚ_[p])
    (ct : Continuous e)
    (hf : ∀ a, φ (algebraMap F L a) = e (algebraMap F (t.adicCompletion F) a)) :
    (EmbeddingPrime.place φ).under (𝓞 F) = t := by
  apply HeightOneSpectrum.ext
  symm
  apply t.isMaximal.eq_of_le ((EmbeddingPrime.place φ).under (𝓞 F)).isPrime.ne_top
  intro a ha
  change algebraMap (𝓞 F) (𝓞 L) a ∈ EmbeddingPrime.ideal φ
  rw [EmbeddingPrime.mem,← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 F) F L,hf]
  have h : ‖algebraMap F (t.adicCompletion F) (algebraMap (𝓞 F) F a)‖ < 1 :=
    (FinitePlace.norm_lt_one_iff_mem F t a).mpr ha
  have lim := (ct.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)
  rw [map_zero] at lim
  obtain ⟨n,hn⟩ := (lim.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists
  rw [Function.comp_apply,dist_zero_right,map_pow,norm_pow] at hn
  exact lt_of_not_ge fun ge => hn.not_ge (one_le_pow₀ ge)

end SplitPlaces
end
end ACSP.TwoLines
