import ACSP.HamiltonDenominators
import ACSP.EndomorphismOrder
/-!
# Integrality above two and odd denominators

If every entry is integral above two, one odd integer clears all
denominators. It suffices to discard the power of two from any
common denominator.
-/
namespace ACSP.Inversion.Integrality
open Module NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
variable {F I W : Type} [Field F] [NumberField F] [AddCommGroup W]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

def AtTwo (x : F) : Prop := ∀ v : Pl, (2 : 𝓞 F) ∈ v.asIdeal → v.valuation F x ≤ 1

theorem multiple (x : F) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ (n • x) := by
  have alg := (IsFractionRing.isAlgebraic_iff ℤ ℚ F (x := x)).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨d,nd,int⟩ := alg.exists_integral_multiple
  refine ⟨d.natAbs,Int.natAbs_ne_zero.mpr nd,?_⟩
  rcases Int.natAbs_eq d with e | e
  · rw [e,natCast_zsmul] at int
    exact int
  rw [e,neg_smul,natCast_zsmul] at int
  simpa using int.neg

theorem odd_multiple {x : F} (h : AtTwo x) : ∃ m : ℕ, Odd m ∧ IsIntegral ℤ (m • x) := by
  obtain ⟨n,hn,hnx⟩ := multiple x
  obtain ⟨k,m,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [mul_smul] at hnx
  refine ⟨m,odd,?_⟩
  suffices mem : m • x ∈ (algebraMap (𝓞 F) F).range by
    obtain ⟨a,ha⟩ := mem
    rw [← ha]
    exact a.property
  apply mem_integers_of_valuation_le_one
  intro v
  by_cases two : (2 : 𝓞 F) ∈ v.asIdeal
  · exact (v.valuation F).integer.nsmul_mem (show x ∈ (v.valuation F).integer from h v two) m
  have e : v.valuation F 2 = 1 := by
    rw [← map_ofNat (algebraMap (𝓞 F) F) 2,valuation_of_algebraMap]
    exact le_antisymm (intValuation_le_one v _) (not_lt.mp
      (mt (intValuation_lt_one_iff_mem v _).mp two))
  have b : v.valuation F ((2^k : ℕ) • (m • x)) ≤ 1 := by
    let a : 𝓞 F := ⟨_,hnx⟩
    change v.valuation F (algebraMap (𝓞 F) F a) ≤ 1
    rw [valuation_of_algebraMap]
    exact intValuation_le_one _ _
  rwa [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,e,one_pow,one_mul] at b

open Filter

theorem odd_multiples [Finite I] {x : I → F} (h : ∀ i, AtTwo (x i)) :
    ∃ m : ℕ, Odd m ∧ ∀ i, IsIntegral ℤ (m • x i) := by
  have p : ∀ᶠ m : OddIndex in atTop, ∀ i, IsIntegral ℤ (m.n • x i) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨m,odd,hi⟩ := odd_multiple (h i)
    filter_upwards [eventually_ge_atTop (⟨m,odd⟩ : OddIndex)] with j hj
    obtain ⟨a,rfl⟩ := hj
    rw [OddIndex.n_mul,mul_smul]
    exact hi.nsmul a.n
  obtain ⟨n,hn⟩ := p.exists
  exact ⟨n.n,n.odd,hn⟩

end
end ACSP.Inversion.Integrality
