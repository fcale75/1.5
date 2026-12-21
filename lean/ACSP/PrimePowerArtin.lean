import ACSP.ArtinCoprime
import Mathlib.Data.Nat.Factorization.Induction

/-! # Only unramified values for characters of prime power order greater than two remain -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum FiniteIdeles Hecke TwoLines
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "K₂" => PadicAlgCl 2
local notation "Primes" => arithmeticPrimes F
variable {χ : 𝔸ᶠ[F]ˣ →* (PadicAlgCl 2)ˣ}

/-- No condition on the Galois character is imposed at places where the
idele character is ramified. -/
def PrimePowerArtin (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (p n : ℕ), p.Prime → ∀ χ : 𝔸ᶠ[F]ˣ →* K₂ˣ, (Set.range χ).Finite → IsLocallyConstant χ →
    (∀ a ∈ positiveElements F, χ ((data F).δ a) = 1) →
    (∀ z, χ z ^ (p^n) = 1) → (∃ z, χ z ^ 2 ≠ 1) → ArtinValues χ

theorem PrimePowerArtin.exponent (h : PrimePowerArtin F)
    (m : ℕ) (posm : 0 < m) (χ : Ad →* K₂ˣ) (fin : (Set.range χ).Finite)
    (lc : IsLocallyConstant χ) (pos : ∀ a ∈ positiveElements F, χ ((data F).δ a) = 1)
    (exp : ∀ z, χ z ^ m = 1) : ArtinValues χ := by
  induction m using Nat.recOnPrimeCoprime generalizing χ with
  | zero => omega
  | prime_pow p n prime =>
    by_cases small : ∀ z, χ z ^ 2 = 1
    · exact artin_quadratic lc pos small
    exact h p n prime χ fin lc pos exp (not_forall.mp small)
  | coprime a b ha hb co ia ib =>
    have pf (k : ℕ) : (Set.range (χ ^ k)).Finite :=
      (fin.image (fun x => x^k)).subset (by rintro _ ⟨x,rfl⟩; exact ⟨χ x,⟨x,rfl⟩,rfl⟩)
    have pl (k : ℕ) : IsLocallyConstant (χ ^ k) := lc.comp (fun x => x ^ k)
    have pp (k : ℕ) (x : Fˣ) (hx : x ∈ positiveElements F) :
        (χ^k) ((data F).δ x) = 1 := by rw [MonoidHom.pow_apply,pos x hx,one_pow]
    apply artin_coprime co
    · apply ib (by omega) _ (pf a) (pl a) (pp a)
      intro z
      rw [MonoidHom.pow_apply,← pow_mul,exp]
    apply ia (by omega) _ (pf b) (pl b) (pp b)
    intro z
    rw [MonoidHom.pow_apply,← pow_mul,mul_comm b a,exp]

theorem PrimePowerArtin.at_units (h : PrimePowerArtin F) : ArtinAtUnits (quadraticReciprocity F) := by
  intro χ fin lc pos
  have : Finite χ.range := fin.to_subtype
  apply h.exponent (Nat.card χ.range) Nat.card_pos χ fin lc pos
  intro z
  exact congrArg Subtype.val (pow_card_eq_one' (x := χ.rangeRestrict z))

def PrimePowerArtin.characters (h : PrimePowerArtin F) : AbelianInput (quadraticReciprocity F) :=
  abelian _ (fun _ => rfl) (Progression.primes_arithmetic prime_progressions) h.at_units

end
end ACSP.QuadraticForms
