import ACSP.DegreeOneExistence
import ACSP.RealPowerDescent

/-! # Frobenius on roots of unity of arbitrary order -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Filter Topology Hermitian
open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
open RationalPlace
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Ω" => AlgebraicClosure F
local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero LocalInertia.closureNorm
  LocalInertia.ultra

theorem frobenius_torsion (v : Pl) {m : ℕ} (hm : m ≠ 0) (good : ¬ below v ∣ m)
    {z : Ω} (hz : z^m = 1) :
    frobeniusAt v z = z^v.asIdeal.absNorm := by
  apply (embeddingAt v).injective
  change embeddingAt v (frobeniusAt v z) = embeddingAt v (z^v.asIdeal.absNorm)
  rw [embedding_action,map_pow]
  have h : (embeddingAt v z)^m = 1 := by rw [← map_pow,hz,map_one]
  have unit : ‖(m : AlgebraicClosure (v.adicCompletion F))‖ = 1 := by
    rw [← map_natCast (algebraMap (v.adicCompletion F) _),LocalInertia.norm_base]
    exact FrobeniusPlaces.norm_natural (below_prime v) (below_mem v) m good
  exact separate unit (by rw [← map_pow,h,map_one])
    (by rw [← pow_mul,mul_comm,pow_mul,h,one_pow])
    ((arithmetic_lift v).choose_spec _ (unit_norm hm h).le)

set_option maxHeartbeats 650000 in
theorem frobenius_conjugate_fix {v : Pl} {m : ℕ} (hm : m ≠ 0)
    (good : ¬ below v ∣ m) (dv : m ∣ v.asIdeal.absNorm - 1)
    {t : Galois F} (conj : IsConj t (frobeniusAt v)) {z : Ω} (hz : z^m = 1) :
    t z = z := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp conj.symm
  have e := frobenius_torsion v hm good (z := g⁻¹ z) (by rw [← map_pow,hz,map_one])
  obtain ⟨k,hk⟩ := dv
  have pos : 0 < v.asIdeal.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  rw [show v.asIdeal.absNorm = m*k+1 by omega,pow_succ,pow_mul,← map_pow,hz,map_one,one_pow,
    one_mul] at e
  change g (frobeniusAt v (g⁻¹ z)) = z
  rw [e,← AlgEquiv.mul_apply,mul_inv_cancel]
  rfl

end
end ACSP.FiniteIdeles

