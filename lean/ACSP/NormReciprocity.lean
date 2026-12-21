import ACSP.NormUnitsAt
import ACSP.NormCharacterPair

/-!
# Reciprocity for finite order characters and the cyclotomic character

We use arithmetic Frobenius. A character at the finite places need
only kill totally positive elements, as its sign can be nontrivial.
-/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Hecke
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

def AwayFromTwo (v : Pl) : Prop :=
  val v ((data F).δ (Units.mk0 (2:F) two_ne_zero)) = 1

theorem awayFromTwo_iff (v : Pl) : AwayFromTwo v ↔ (2 : 𝓞 F) ∉ v.asIdeal := by
  let a := Units.mk0 (2:F) two_ne_zero
  have e : (val v ((data F).δ a) : WithZero (Multiplicative ℤ)) = v.intValuation 2 := by
    rw [show val v ((data F).δ a) = _ from agrees v a,valuationOfNeZero_eq,
      ← valuation_of_algebraMap (K := F)]
    change v.valuation F 2 = v.valuation F (algebraMap (𝓞 F) F 2)
    rw [map_ofNat (algebraMap (𝓞 F) F)]
  unfold AwayFromTwo
  rw [← WithZero.coe_inj,WithZero.coe_one,e,← intValuation_lt_one_iff_mem,not_lt]
  exact ⟨fun h => h.ge,fun h => le_antisymm (v.intValuation_le_one _) h⟩

structure AbelianInput (R : Reciprocity F) where
  artin : ∀ χ : 𝔸ᶠ[F]ˣ →* K₂ˣ, (Set.range χ).Finite → IsLocallyConstant χ →
    (∀ a : Fˣ, (∀ σ : F →+* ℝ, 0 < σ a.val) → χ ((data F).δ a) = 1) →
      ∃ η : Galois F →* K₂ˣ, IsLocallyConstant η ∧
        ∀ v : Pl, (∀ z, Supported v z → z ∈ (integral F).units → χ z = 1) →
          R.inertia v ≤ η.ker ∧ ∀ z, Uniformizer v z → η (R.frob v) = χ z
  cyclotomic : Galois F →* K₂ˣ
  continuous : Continuous fun g => (cyclotomic g).val
  good : ∀ v : Pl, AwayFromTwo v →
    R.inertia v ≤ cyclotomic.ker ∧ (cyclotomic (R.frob v)).val = v.asIdeal.absNorm

end
end ACSP.FiniteIdeles
