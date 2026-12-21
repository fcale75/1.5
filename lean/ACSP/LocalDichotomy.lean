import ACSP.LocalAbelianOrder
import ACSP.AbelianDichotomy

/-! # The order-two criterion from local restrictions

The first criterion works at any set of places whose local orders
have common divisor at most two. The second uses degree-one primes.
-/
namespace ACSP.Arithmetic
open Topology Filter Kernel NumberField IsDedekindDomain
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R ι : Type} [Group R] {N : LocalGroups ι} [SecondCountableTopology N.H]
    {δ : R →* N.H} {V : OpenSubgroup N.H}

theorem PrimeInvariance.dichotomy (h : PrimeInvariance δ V) (cp : IsCompact (V : Set N.H))
    (bound : (circleCharacters (GroupOf δ V) (p δ V).ker).ncard ∣ 2) :
    AbelianDichotomy δ (congruence δ V cp).ker := by
  have := h.perfect
  exact abelian_dichotomy δ V cp (MulEquiv.refl R) h.dense bound h.vanish

theorem PrimeInvariance.dichotomy_of_metaplectic (h : PrimeInvariance δ V) (cp : IsCompact (V : Set N.H))
    (bound : Nat.card (MeasurableMeta δ) ∣ 2) :
    AbelianDichotomy δ (congruence δ V cp).ker := by
  apply h.dichotomy cp
  rw [← h.card_characters cp]
  exact (h.dvd_metaplectic cp).trans bound

theorem PrimeInvariance.dichotomy_at (h : PrimeInvariance δ V) (cp : IsCompact (V : Set N.H))
    {v : ι} (normal : CentralOrFull (N.G v)) (higher : InvertedAt δ v)
    (bound : Nat.card (LocalH2 (N.G v)) ∣ 2) :
    AbelianDichotomy δ (congruence δ V cp).ker :=
  h.dichotomy cp ((h.invariant_dvd_at cp normal higher).trans bound)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem PrimeInvariance.dichotomy_of_local_orders
    {A : LocalGroups Pl} [SecondCountableTopology A.H] {ρ : R →* A.H} {U : OpenSubgroup A.H}
    (h : PrimeInvariance ρ U) (cp : IsCompact (U : Set A.H))
    (normal : ∀ v, CentralOrFull (A.G v)) (higher : ∀ v, InvertedAt ρ v)
    (bound : ∀ᶠ v : Pl in cofinite, FiniteIsometries.AtOdd.degreeOne v → Nat.card (LocalH2 (A.G v)) ∣ v.asIdeal.absNorm - 1) :
    AbelianDichotomy ρ (congruence ρ U cp).ker := by
  apply h.dichotomy cp
  apply FiniteIdeles.degree_one_divisor (F := F)
  filter_upwards [bound] with v hv
  exact fun d => (h.invariant_dvd_at cp (normal v) (higher v)).trans (hv d)

end
end ACSP.Arithmetic
