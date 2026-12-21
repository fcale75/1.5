import ACSP.FrobeniusTorsion

/-! # The common divisors of the residue group orders over a totally real field -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Filter Topology Hermitian
open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
open RationalPlace
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Ω" => AlgebraicClosure F
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem good_degree_one {P : Pl → Prop} (good : ∀ᶠ v in cofinite, degreeOne v → P v)
    (m : ℕ) (z : Ω) (g : Galois F) :
    ∃ v : Pl, degreeOne v ∧ P v ∧ m < below v ∧
      ∃ t : Galois F, IsConj t (frobeniusAt v) ∧ t z = g z := by
  have fin := ((mem_cofinite.mp good).image below).union (Set.finite_Iic m)
  have near : ∀ᶠ t : Galois F in 𝓝 g, g⁻¹ * t ∈ MulAction.stabilizer (Galois F) z :=
    ((stabilizer_isOpen_of_isIntegral z).preimage
      (continuous_const.mul continuous_id)).mem_nhds
        (by change g⁻¹ * g ∈ MulAction.stabilizer (Galois F) z; rw [inv_mul_cancel]; exact Subgroup.one_mem _)
  obtain ⟨t,⟨v,hv,out,conj⟩,mem⟩ := (degree_one_dense F _ fin).inter_nhds_nonempty near
  refine ⟨v,hv,?_,lt_of_not_ge (fun e => out (Or.inr e)),t,conj,?_⟩
  · by_contra bad
    exact out (Or.inl ⟨v,fun h => bad (h hv),rfl⟩)
  have eq : (g⁻¹ * t) z = z := mem
  simpa only [← AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg g eq

/-- If m divides Nv - 1 at almost every degree-one place, then complex
conjugation both fixes and inverts every m-th root of unity. -/
theorem degree_one_divisor [IsTotallyReal F] {m : ℕ}
    (dv : ∀ᶠ v : Pl in cofinite, degreeOne v → m ∣ v.asIdeal.absNorm - 1) : m ∣ 2 := by
  obtain ⟨c,hc⟩ := conjugation (F := F)
  have hm : m ≠ 0 := by
    obtain ⟨v,hv,d,_⟩ := good_degree_one dv 0 1 c
    intro e
    rw [e,zero_dvd_iff] at d
    have h := (prime_norm hv).two_le
    omega
  have : NeZero m := ⟨hm⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  obtain ⟨v,_,d,gt,t,conj,e⟩ := good_degree_one dv m z c
  have fix := frobenius_conjugate_fix hm
    (fun h => gt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h)) d conj hz.pow_eq_one
  rw [e,hc m hm z hz.pow_eq_one] at fix
  apply hz.dvd_of_pow_eq_one
  rw [sq,← show z * z⁻¹ = z*z by rw [fix]]
  exact mul_inv_cancel₀ (hz.ne_zero hm)

end
end ACSP.FiniteIdeles

