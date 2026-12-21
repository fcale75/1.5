import ACSP.CyclotomicPrimeCount

/-! # Summing the first prime terms over all characters -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "X" => DirichletCharacter ℂ p

def contribution (p : ℕ) [Fact p.Prime] (s : ℝ) (v : Pl) :=
  ∑ χ : DirichletCharacter ℂ p, weighted (normChar K χ) s v

theorem contribution_nonneg (s : ℝ) (v : Pl) : 0 ≤ contribution p s v := by
  by_cases unit : IsUnit (v.asIdeal.absNorm : ZMod p)
  · have eq (χ : X) : normChar K χ v.asIdeal = χ (v.asIdeal.absNorm : ZMod p) := by
      by_cases t : χ = 1
      · rw [normChar,ite_eq_left t]
        subst χ
        exact (MulChar.one_apply unit).symm
      rw [normChar,ite_eq_right t]
      rfl
    unfold contribution weighted
    simp_rw [eq]
    rw [← Finset.sum_mul,← Complex.re_sum,DirichletCharacter.sum_characters_eq]
    apply mul_nonneg _ (mass_nonneg _ _)
    split <;> simp
  apply Finset.sum_nonneg
  intro χ _
  apply mul_nonneg _ (mass_nonneg _ _)
  by_cases t : χ = 1
  · simp [normChar,t]
  rw [normChar,ite_eq_right t]
  change 0 ≤ (χ (v.asIdeal.absNorm : ZMod p)).re
  rw [χ.map_nonunit unit]
  simp

theorem contribution_split (s : ℝ) (v : Pl) (e : (v.asIdeal.absNorm : ZMod p) = 1) :
    contribution p s v = ((p-1:ℕ):ℝ) * mass s v.asIdeal := by
  have value (χ : X) : normChar K χ v.asIdeal = 1 := by
    unfold normChar
    split
    · rfl
    change χ (v.asIdeal.absNorm : ZMod p) = 1
    rw [e,map_one]
  have card : Fintype.card X = p-1 := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_prime hp.out]
  simp [contribution,weighted,value,card]

theorem sum_contribution (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    {s : ℝ} (hs : 1 < s) :
    HasSum (contribution (K := K) p s)
      (∑ χ : DirichletCharacter ℂ p, primePart (normChar K χ) s) := by
  exact hasSum_sum fun χ _ => (weighted_sum (normChar_bound K χ) hs).hasSum

end
end ACSP.PrimeSeries
