import ACSP.AbelianDegreeOne
import ACSP.UnboundedPlaces

/-! # Split auxiliary primes satisfying a cofinite degree-one condition -/
namespace ACSP.Auxiliary.EmbeddingPrime
open NumberField IsDedekindDomain Filter Arithmetic.FiniteIsometries
open Arithmetic.FiniteIsometries.AtOdd
noncomputable section
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem prime_below (σ : F →+* ℚ_[p]) : below (place σ) = p :=
  ((Nat.prime_dvd_prime_iff_eq Fact.out (below_prime (place σ))).mp
    ((nat_mem σ _).mp (below_mem (place σ)))).symm

theorem residue_degree (σ : F →+* ℚ_[p]) : (place σ).asIdeal.inertiaDeg ℤ = 1 := by
  let f : 𝓞 F →+* ZMod p := PadicInt.toZMod.comp (integers σ)
  have onto : Function.Surjective f := by
    intro a
    exact ⟨a.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  have eq : (place σ).asIdeal = RingHom.ker f := by
    ext a
    change integers σ a ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ PadicInt.toZMod (integers σ a) = 0
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod]
  have norm : (place σ).asIdeal.absNorm = p := by
    rw [eq,Ideal.absNorm_apply]
    exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective onto).toEquiv).trans
      (Nat.card_eq_fintype_card.trans (ZMod.card p))
  rw [norm_prime,prime_below] at norm
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (norm.trans (pow_one p).symm)

theorem eventually_at_embeddings {P : Pl → Prop}
    (h : ∀ᶠ v in cofinite, degreeOne v → P v) :
    ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], b < t → ∀ σ : F →+* ℚ_[t], P (place σ) := by
  have good := (Counting.unramified_almost (F := F)).and h
  obtain ⟨b,hb⟩ := ((mem_cofinite.mp good).image below).bddAbove
  refine ⟨max b 2,?_⟩
  intro t ht gt σ
  obtain ⟨lt,odd⟩ := max_lt_iff.mp gt
  have ok : (place σ).asIdeal.ramificationIdx ℤ = 1 ∧
      (degreeOne (place σ) → P (place σ)) := by
    by_contra bad
    exact lt.not_ge (hb ⟨place σ,bad,prime_below σ⟩)
  exact ok.2 ((degree_one_iff _).mpr ⟨ok.1,residue_degree σ,by rw [prime_below]; exact odd.ne'⟩)

end
end ACSP.Auxiliary.EmbeddingPrime

namespace ACSP.Arithmetic
open NumberField IsDedekindDomain Filter Hermitian Hermitian.QuaternionModel Auxiliary
open FiniteIsometries
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] (B : QuaternionModel F D)

theorem unbounded_of_degree_one {P : HeightOneSpectrum (𝓞 F) → Prop}
    (h : ∀ᶠ v in cofinite, AtOdd.degreeOne v → P v) : UnboundedPlaces B P := by
  obtain ⟨b,hb⟩ := EmbeddingPrime.eventually_at_embeddings h
  exact unbounded_of_eventual B ⟨b,fun t _ ht _ y => hb t ht y.σ⟩

end ACSP.Arithmetic
