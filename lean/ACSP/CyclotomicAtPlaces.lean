import ACSP.CyclotomicSeparation

/-! # The cyclotomic character at a decomposition group and away from its prime -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology Hermitian
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero LocalInertia.closureNorm
  LocalInertia.ultra
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]
open IsUltrametricDist
namespace RationalPlace
variable (v : HeightOneSpectrum (𝓞 F))
local notation "Kᵥ" => v.adicCompletion F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)
variable (P : FrobeniusPlaces F)


theorem on_decomposition {p : ℕ} [Fact p.Prime] (g : Galois Kᵥ) :
    LocalInertia.powerCharacter F p (P.decomposition v g) =
      LocalInertia.powerCharacter Kᵥ p g := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (p^n)
  have hy := hx.map_of_injective (P.embed v).injective
  apply ZMod.val_injective
  apply hy.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  have e : P.decomposition v g x =
      x ^ ((LocalInertia.powerCharacter F p (P.decomposition v g)).val.toZModPow n).val :=
    cyclotomicCharacter.spec p
      (MulSemiringAction.toRingAut (Galois F) (AlgebraicClosure F) (P.decomposition v g)) x hx.pow_eq_one
  have a : g (P.embed v x) =
      (P.embed v x) ^ ((LocalInertia.powerCharacter Kᵥ p g).val.toZModPow n).val :=
    cyclotomicCharacter.spec p
      (MulSemiringAction.toRingAut (Galois Kᵥ) Ω g) _ hy.pow_eq_one
  rw [← map_pow,← e,P.decomposition_action,a]

theorem away_norm {p : ℕ} [Fact p.Prime] (ne : prime v ≠ p) (n : ℕ) :
    ‖((p^n : ℕ) : Ω)‖ = 1 := by
  rw [← map_natCast (algebraMap Kᵥ Ω),LocalInertia.norm_base,Nat.cast_pow,norm_pow]
  have h := FrobeniusPlaces.norm_natural (is_prime v) (mem v) p
    (mt (Nat.prime_dvd_prime_iff_eq (is_prime v) Fact.out).mp ne)
  rw [h,one_pow]

theorem on_inertia {p : ℕ} [Fact p.Prime] (ne : prime v ≠ p)
    (g : Galois F) (hg : g ∈ P.inertiaGroup v) :
    LocalInertia.powerCharacter F p g = 1 := by
  obtain ⟨s,hs,rfl⟩ := hg
  apply Units.ext
  rw [Units.val_one,← Nat.cast_one (R := ℤ_[p])]
  apply power_value
  intro n x hx
  apply (P.embed v).injective
  rw [pow_one,P.decomposition_action]
  have h : P.embed v x ^ p^n = 1 := by rw [← map_pow,hx,map_one]
  exact separate (away_norm v ne n) (by rw [← map_pow,h,map_one]) h
    (hs _ (unit_norm (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) h).le)

theorem on_frob {p : ℕ} [Fact p.Prime] (ne : prime v ≠ p) (ar : P.arithmetic) :
    (LocalInertia.powerCharacter F p (P.frob v)).val = (v.asIdeal.absNorm : ℤ_[p]) := by
  apply power_value
  intro n x hx
  apply (P.embed v).injective
  rw [P.action,map_pow]
  have h : P.embed v x ^ p^n = 1 := by rw [← map_pow,hx,map_one]
  exact separate (away_norm v ne n) (by rw [← map_pow,h,map_one])
    (by rw [← pow_mul,mul_comm,pow_mul,h,one_pow])
    (ar v _ (unit_norm (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) h).le)

end RationalPlace
end
end ACSP.FiniteIdeles
