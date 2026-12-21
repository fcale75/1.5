import ACSP.SplitPair
import ACSP.PrimeFibers

/-! # The fixed exceptional set in the quadratic extension -/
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


theorem below_under (q : Pr) : below (q.under (𝓞 F)) = below q := by
  let n := below (q.under (𝓞 F))
  have h : (n : 𝓞 L) ∈ q.asIdeal := by
    have h := below_mem (q.under (𝓞 F))
    change algebraMap (𝓞 F) (𝓞 L) (n : 𝓞 F) ∈ q.asIdeal at h
    rwa [map_natCast] at h
  have zero := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_natCast] at zero
  exact ((Nat.prime_dvd_prime_iff_eq (below_prime q) (below_prime (q.under (𝓞 F)))).mp
    ((CharP.cast_eq_zero_iff _ (below q) _).mp zero)).symm

theorem finite_above {S : Set Pl} (fin : S.Finite) :
    {q : Pr | q.under (𝓞 F) ∈ S}.Finite := by
  have h : {q : Pr | below q ∈ below '' S}.Finite :=
    (Filter.eventually_cofinite.mp (Counting.avoids_almost (F := L) (fin.image below))).subset
      (fun _ h => fun j => j h)
  exact h.subset fun q hq => ⟨q.under (𝓞 F),hq,below_under q⟩

theorem build {S : Set Pl} (fin : S.Finite)
    (single : ∀ q ∈ S, q ≠ t → below q ≠ p)
    (σ : L ≃+* L)
    (norm : ∀ x : 𝓞 L, ∃ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 L) b = x * RingOfIntegers.mapRingEquiv σ x)
    (w : Pr) (two : (2 : 𝓞 L) ∈ w.asIdeal) (moved : conjugatePrime σ w ≠ w)
    (φ : L →+* ℚ_[p]) (loc : (EmbeddingPrime.place φ).under (𝓞 F) = t) :
    ∃ P : SplitPlaces L p, P.σ = σ ∧ P.v = w ∧ P.φ = φ ∧
      ∀ q : Pr, q.under (𝓞 F) ∈ S →
        q = P.v ∨ q = P.v' ∨ q = P.t ∨ q = P.t' ∨ q ∈ P.S := by
  classical
  let T := {q : Pr | q.under (𝓞 F) ∈ S ∧ q.under (𝓞 F) ≠ t ∧ q ≠ w ∧ q ≠ conjugatePrime σ w}
  have hT : T.Finite := (finite_above fin).subset (fun _ h => h.1)
  have diff (q : Pr) (h : q ∈ hT.toFinset) : (p : 𝓞 L) ∉ q.asIdeal := by
    have hq := hT.mem_toFinset.mp h
    intro a
    have zero := Ideal.Quotient.eq_zero_iff_mem.mpr a
    rw [map_natCast] at zero
    apply single _ hq.1 hq.2.1
    rw [below_under]
    exact (Nat.prime_dvd_prime_iff_eq (below_prime q) Fact.out).mp
      ((CharP.cast_eq_zero_iff _ (below q) _).mp zero)
  let P : SplitPlaces L p :=
    ⟨σ,w,two,moved,φ,hT.toFinset,fun h => (hT.mem_toFinset.mp h).2.2.1 rfl,
      fun h => (hT.mem_toFinset.mp h).2.2.2 rfl,diff⟩
  refine ⟨P,rfl,rfl,rfl,fun q hq => ?_⟩
  by_cases a : q = w
  · exact Or.inl a
  by_cases b : q = conjugatePrime σ w
  · exact Or.inr (Or.inl b)
  refine Or.inr (Or.inr ?_)
  by_cases c : q.under (𝓞 F) = t
  · rcases pair σ norm (c.trans loc.symm) with e|e
    · exact Or.inl e
    right
    left
    refine e.trans (HeightOneSpectrum.ext ?_)
    ext x
    change RingOfIntegers.mapRingEquiv σ x ∈ EmbeddingPrime.ideal φ ↔
      x ∈ EmbeddingPrime.ideal (φ.comp σ.toRingHom)
    rw [EmbeddingPrime.mem,EmbeddingPrime.mem]
    rfl
  exact Or.inr (Or.inr (hT.mem_toFinset.mpr ⟨hq,c,a,b⟩))

end SplitPlaces
end
end ACSP.TwoLines
