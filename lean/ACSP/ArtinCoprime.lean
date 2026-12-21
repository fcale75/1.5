import ACSP.ArtinAtTwo

/-! # Combining Frobenius values for coprime powers of a character -/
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

theorem coprime_product {G : Type} [CommGroup G] {m n : ℕ} (h : m.Coprime n) (x : G) :
    (x ^ m) ^ m.gcdA n * (x ^ n) ^ m.gcdB n = x := by
  have e := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one,Nat.cast_one] at e
  rw [← zpow_natCast,← zpow_natCast x n,← zpow_mul,← zpow_mul,← zpow_add,← e,zpow_one]

theorem artin_coprime {m n : ℕ} (co : m.Coprime n)
    (hm : ArtinValues (χ ^ m)) (hn : ArtinValues (χ ^ n)) : ArtinValues χ := by
  obtain ⟨a,ca,ha⟩ := hm
  obtain ⟨b,cb,hb⟩ := hn
  refine ⟨a ^ m.gcdA n * b ^ m.gcdB n,ca.comp₂ cb (fun x y => x ^ m.gcdA n * y ^ m.gcdB n),?_⟩
  intro w hw
  have trivial (k : ℕ) (z : Ad) (s : Supported w z) (u : z ∈ (integral F).units) :
      (χ^k) z = 1 := by rw [MonoidHom.pow_apply,hw z s u,one_pow]
  obtain ⟨ia,fa⟩ := ha w (trivial m)
  obtain ⟨ib,fb⟩ := hb w (trivial n)
  constructor
  · intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.mul_apply,MonoidHom.zpow_apply,MonoidHom.zpow_apply,
      MonoidHom.mem_ker.mp (ia hg),MonoidHom.mem_ker.mp (ib hg),one_zpow,one_zpow,one_mul]
  intro z hz
  rw [MonoidHom.mul_apply,MonoidHom.zpow_apply,MonoidHom.zpow_apply,fa z hz,fb z hz,
    MonoidHom.pow_apply,MonoidHom.pow_apply,coprime_product co]

end
end ACSP.QuadraticForms
