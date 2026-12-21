import ACSP.RationalQuaternionNorm
import ACSP.CompletionComparison
import ACSP.InertiaReciprocity

/-! # The unique prime over p when the ground field is rational -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology Hermitian
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero LocalInertia.closureNorm
  LocalInertia.ultra
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]
namespace RationalPlace
variable [IsTotallyReal F] [Subsingleton (F →+* ℝ)] (v : HeightOneSpectrum (𝓞 F))
local notation "Kᵥ" => v.adicCompletion F


abbrev prime (v : Pl) := ringChar ((𝓞 F) ⧸ v.asIdeal)

omit [IsTotallyReal F] [Subsingleton (F →+* ℝ)] in
theorem is_prime : (prime v).Prime := CharP.char_is_prime ((𝓞 F) ⧸ v.asIdeal) _

local instance fact : Fact (prime v).Prime := ⟨is_prime v⟩

omit [IsTotallyReal F] [Subsingleton (F →+* ℝ)] [NumberField F] in
theorem mem : (prime v : 𝓞 F) ∈ v.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
  exact CharP.cast_eq_zero ((𝓞 F) ⧸ v.asIdeal) _

theorem span_norm (p : ℕ) :
    (Ideal.span {(p : 𝓞 F)}).absNorm = p := by
  have rank : Module.finrank ℚ F = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap ℚ F).injective,QuaternionModel.rational_onto F⟩
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,rank,pow_one]

theorem generated (w : Pl) (h : (prime v : 𝓞 F) ∈ w.asIdeal) :
    Ideal.span {(prime v : 𝓞 F)} = w.asIdeal := by
  have hp := Ideal.isPrime_of_irreducible_absNorm
    (I := Ideal.span {(prime v : 𝓞 F)}) (by rw [span_norm]; exact is_prime v)
  have nz : Ideal.span {(prime v : 𝓞 F)} ≠ ⊥ :=
    fun e => (is_prime v).ne_zero ((span_norm (F := F) _).symm.trans (Ideal.absNorm_eq_zero_iff.mpr e))
  exact (hp.isMaximal nz).eq_of_le w.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h)

theorem unique (w : Pl) (h : (prime v : 𝓞 F) ∈ w.asIdeal) : v = w :=
  HeightOneSpectrum.ext ((generated v v (mem v)).symm.trans (generated v w h))

theorem norm : v.asIdeal.absNorm = prime v := by
  rw [← generated v v (mem v),span_norm]

theorem value : Valued.v (prime v : Kᵥ) = WithZero.exp (-1 : ℤ) := by
  have h := LocalHamilton.valued_integer v (prime v : 𝓞 F)
  rw [map_natCast,v.intValuation_eq_exp_neg_multiplicity
    (Nat.cast_ne_zero.mpr (is_prime v).ne_zero),generated v v (mem v),
    multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.ne_bot),Nat.cast_one] at h
  exact h

theorem padic :
    ∃ e : Kᵥ ≃+* ℚ_[prime v], Continuous e ∧ Continuous e.symm := by
  let i : ℚ ≃+* F := RingEquiv.ofBijective (algebraMap ℚ F)
    ⟨(algebraMap ℚ F).injective,QuaternionModel.rational_onto F⟩
  let σ := (algebraMap ℚ ℚ_[prime v]).comp i.symm.toRingHom
  have eq := unique v _ (Auxiliary.EmbeddingPrime.over σ)
  suffices h : ∀ w : Pl, v = w → ∃ e : w.adicCompletion F ≃+* ℚ_[prime v],
      Continuous e ∧ Continuous e.symm from h v rfl
  intro w hw
  rw [hw.symm.trans eq]
  obtain ⟨e,ct,ct',_⟩ := PrimeTopology.padic σ
  exact ⟨e,ct,ct'⟩

end RationalPlace
end
end ACSP.FiniteIdeles
