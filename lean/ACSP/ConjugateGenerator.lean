import ACSP.SingleDenominator
import ACSP.EmbeddingPrime
import ACSP.PrimeGenerator

/-! # A principal power of a prime moved by conjugation -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "ι" => algebraMap (𝓞 E) E


namespace PrimeGenerator

def conjugatePrime (σ : E ≃+* E) (v : Pl) : Pl :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv σ).toRingHom
    (RingOfIntegers.mapRingEquiv σ).surjective v

theorem unit_at (φ : E →+* ℚ_[p]) (b : 𝓞 E)
    (hb : b ∉ (EmbeddingPrime.place φ).asIdeal) :
    ∃ u : ℤ_[p]ˣ, (u.val : ℚ_[p]) = φ ((ι) b) := by
  have h : IsUnit (EmbeddingPrime.integers φ b) :=
    PadicInt.isUnit_iff.mpr (EmbeddingPrime.unit φ b hb)
  exact ⟨h.unit,rfl⟩

theorem generator (v : Pl) (two : (2 : 𝓞 E) ∈ v.asIdeal) (σ : E ≃+* E)
    (moved : conjugatePrime σ v ≠ v) (φ : E →+* ℚ_[p]) (odd : p ≠ 2) :
    ∃ (γ : Eˣ) (u w : ℤ_[p]ˣ),
      v.valuationOfNeZero γ ≠ v.valuationOfNeZero (Units.map σ.toMonoidHom γ) ∧
      (u.val : ℚ_[p]) = φ γ.val ∧ (w.val : ℚ_[p]) = φ (σ γ.val) ∧
      ∀ q : Pl, q ≠ v → q.valuationOfNeZero γ = 1 := by
  obtain ⟨b,nz,bv,away⟩ := SplitApprox.prime_power v
  let γ := Units.mk0 ((ι) b) ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr nz)
  have unit (ψ : E →+* ℚ_[p]) : ∃ u : ℤ_[p]ˣ, (u.val : ℚ_[p]) = ψ γ.val :=
    unit_at ψ b (away _ (EmbeddingPrime.away ψ (by simpa using two) odd))
  obtain ⟨u,hu⟩ := unit φ
  obtain ⟨w,hw⟩ := unit (φ.comp σ.toRingHom)
  refine ⟨γ,u,w,?_,hu,hw,?_⟩
  · intro eq
    have left := (v.valuation_lt_one_iff_mem (K := E) b).mpr bv
    have right : v.valuation E (σ ((ι) b)) = 1 :=
      (v.valuation_eq_one_iff_notMem (K := E) (r := RingOfIntegers.mapRingEquiv σ b)).mpr
        (away _ moved)
    have same := congrArg (fun x : Multiplicative ℤ => (x : WithZero (Multiplicative ℤ))) eq
    rw [valuationOfNeZero_eq,valuationOfNeZero_eq] at same
    exact left.ne (same.trans right)
  intro q hq
  apply WithZero.coe_injective
  rw [valuationOfNeZero_eq,WithZero.coe_one]
  exact (q.valuation_eq_one_iff_notMem (K := E)).mpr (away _ hq)

end PrimeGenerator
end
end ACSP.TwoLines
