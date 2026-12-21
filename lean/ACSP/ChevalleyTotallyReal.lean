import ACSP.QualitativeChebotarev
import ACSP.UnitPowerTest

/-! # Chevalley's theorem for units of a totally real number field -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "U" => (𝓞 F)ˣ

/-- The testing modulus is squarefree and can avoid any finite set. -/
theorem unit_tests_away (n : ℕ) (hn : n ≠ 0) (S : Set Pl) (fin : S.Finite) :
    ∃ B : Set Pl, B.Finite ∧ Disjoint B S ∧ (∀ v ∈ B, ((2*n : ℕ) : 𝓞 F) ∉ v.asIdeal) ∧
      ∀ u : U, (∀ v ∈ B, u.val - 1 ∈ v.asIdeal) → ∃ b : U, b^n = u :=
  (arithmeticPrimes F).tests_away n hn S fin

theorem chevalley_totally_real : Chevalley F := (arithmeticPrimes F).chevalley

end ACSP.FiniteIdeles

