import ACSP.DegreeOneDivisor

/-! # A second degree-one prime with prescribed action on roots of unity -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Filter Hermitian
open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "Ω" => AlgebraicClosure F
local notation "Pl" => HeightOneSpectrum (𝓞 F)

/-- We can avoid any finite exceptional set and impose q = -1 modulo m. -/
theorem degree_one_inverse {P : Pl → Prop} (good : ∀ᶠ v in cofinite, degreeOne v → P v)
    {m : ℕ} (hm : m ≠ 0) (b : ℕ) :
    ∃ v : Pl, degreeOne v ∧ P v ∧ b < below v ∧ m ∣ below v + 1 := by
  obtain ⟨c,hc⟩ := conjugation (F := F)
  have : NeZero m := ⟨hm⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  obtain ⟨v,hv,hP,gt,t,conj,act⟩ := good_degree_one good (max b m) z c
  obtain ⟨lt,large⟩ := max_lt_iff.mp gt
  refine ⟨v,hv,hP,lt,hz.dvd_of_pow_eq_one _ ?_⟩
  have eq : t z = z ^ below v := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp conj.symm
    have val := frobenius_torsion v hm
      (fun d => large.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) d))
      (z := g⁻¹ z) (by rw [← map_pow,hz.pow_eq_one,map_one])
    change g (frobeniusAt v (g⁻¹ z)) = _
    rw [val,norm_prime,hv.2.1,pow_one,map_pow,← AlgEquiv.mul_apply,mul_inv_cancel]
    rfl
  rw [pow_succ,← eq,act,hc m hm z hz.pow_eq_one,inv_mul_cancel₀ (hz.ne_zero hm)]

end
end ACSP.FiniteIdeles
