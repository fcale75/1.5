import ACSP.PrimeCyclicField

/-! # Frobenius at a place with a rational local embedding -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain IntermediateField Hermitian Auxiliary
open RationalPlace
noncomputable section
namespace Progression
variable {F : Type} [Field F] [NumberField F]
local notation "Ω" => AlgebraicClosure F
local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero LocalInertia.closureNorm
  LocalInertia.ultra
variable {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]

theorem norm_of_embedding (σ : F →+* ℚ_[q]) :
    (EmbeddingPrime.place σ).asIdeal.absNorm = q := by
  let f := PadicInt.toZMod.comp (EmbeddingPrime.integers σ)
  have eq : (EmbeddingPrime.place σ).asIdeal = RingHom.ker f := by
    change (IsLocalRing.maximalIdeal ℤ_[q]).comap (EmbeddingPrime.integers σ) = _
    rw [← PadicInt.ker_toZMod]
    rfl
  rw [eq,Ideal.absNorm_apply]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective f)).toEquiv).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])

theorem fixed_at_embedding (E : IntermediateField F Ω) (τ : E →+* ℚ_[q]) :
    ∃ (v : Pl) (t : Galois F), v.asIdeal.absNorm = q ∧ IsConj t (frobeniusAt v) ∧
      t ∈ E.fixingSubgroup := by
  let σ := τ.comp (algebraMap F E)
  let v := EmbeddingPrime.place σ
  obtain ⟨a,_,_,base⟩ := PrimeTopology.padic σ
  let j := algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))
  let b := a.symm.toRingHom.comp τ
  have : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.tower_top (K := F) E
  obtain ⟨k,hk⟩ := extend (L := Ω) (j.comp b)
  have eq (x : F) : k (algebraMap F Ω x) = embeddingAt v (algebraMap F Ω x) := by
    rw [(embeddingAt v).commutes,IsScalarTower.algebraMap_apply F E Ω,hk]
    change j (a.symm (σ x)) = _
    rw [← base x,RingEquiv.symm_apply_apply]
    exact (IsScalarTower.algebraMap_apply F (v.adicCompletion F) _ x).symm
  obtain ⟨g,hg⟩ := conjugate (F := F) (embeddingAt v).toRingHom k eq
  let t := g⁻¹ * frobeniusAt v * g
  refine ⟨v,t,norm_of_embedding σ,(isConj_iff.mpr ⟨g⁻¹,by rw [inv_inv]⟩).symm,?_⟩
  apply (mem_fixingSubgroup_iff E t).mpr
  intro x hx
  have same : frobeniusAt v (g x) = g x := by
    apply (embeddingAt v).injective
    change embeddingAt v (frobeniusAt v (g x)) = embeddingAt v (g x)
    rw [embedding_action]
    have e : embeddingAt v (g x) = j (b ⟨x,hx⟩) := (hg x).trans (hk ⟨x,hx⟩)
    rw [e]
    exact (localAt v).commutes _
  change g⁻¹ (frobeniusAt v (g x)) = x
  rw [same,← AlgEquiv.mul_apply,inv_mul_cancel]
  rfl

theorem frobenius_power {v : Pl} (norm : v.asIdeal.absNorm = q) (ne : p ≠ q)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p) :
    frobeniusAt v ζ = ζ^q := by
  have eq : prime v = q := by
    have dv : prime v ∣ v.asIdeal.absNorm := by
      rw [Ideal.absNorm_apply]
      let k := (𝓞 F) ⧸ v.asIdeal
      change ringChar k ∣ Nat.card k
      rw [← ringChar.spec,← nsmul_one]
      let _ := Fintype.ofFinite k
      rw [Nat.card_eq_fintype_card]
      exact card_nsmul_eq_zero
    rw [norm] at dv
    exact (Nat.prime_dvd_prime_iff_eq (is_prime v) hq.out).mp dv
  apply (embeddingAt v).injective
  change embeddingAt v (frobeniusAt v ζ) = embeddingAt v (ζ^q)
  rw [embedding_action,map_pow]
  have h : (embeddingAt v ζ)^p = 1 := by rw [← map_pow,hζ.pow_eq_one,map_one]
  have unit := away_norm v (p := p) (ne.symm ∘ (eq.symm.trans ·)) 1
  rw [pow_one] at unit
  have red := (arithmetic_lift v).choose_spec _ (unit_norm hp.out.ne_zero h).le
  change ‖localAt v (embeddingAt v ζ) - (embeddingAt v ζ) ^ v.asIdeal.absNorm‖ < 1 at red
  rw [norm] at red
  exact separate unit (by rw [← map_pow,h,map_one])
    (by rw [← pow_mul,mul_comm,pow_mul,h,one_pow]) red

end Progression
end
end ACSP.FiniteIdeles
