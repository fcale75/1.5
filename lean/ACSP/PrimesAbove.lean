import ACSP.EmbeddingUnits
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Locating every prime over p

A list of [F : ℚ] distinct embeddings into ℚ_p accounts for all
primes over p. The norms of the corresponding prime ideals are
at least p, while the norm of (p) is exactly p^[F : ℚ].
-/
namespace ACSP.Auxiliary.EmbeddingPrime
open NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem cover {I : Type} [Fintype I] (σ : I → F →+* ℚ_[p])
    (inj : Function.Injective σ) (card : Fintype.card I = Module.finrank ℚ F)
    (v : Pl) (hp : (p : 𝓞 F) ∈ v.asIdeal) : ∃ i, v = place (σ i) := by
  classical
  by_contra! missing
  let P := fun i => (place (σ i)).asIdeal
  have cop : (↑(Finset.univ : Finset I) : Set I).Pairwise (Function.onFun IsCoprime P) := by
    intro i _ j _ ne
    apply Ideal.isCoprime_of_isMaximal
    exact fun eq => distinct (inj.ne ne) (asIdeal_injective eq)
  have apart : IsCoprime v.asIdeal (∏ i, P i) :=
    IsCoprime.prod_right fun i _ =>
      Ideal.isCoprime_of_isMaximal fun eq => missing i (asIdeal_injective eq)
  have le : Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal * ∏ i, P i := by
    rw [Ideal.mul_eq_inf_of_isCoprime apart,Ideal.prod_eq_iInf_of_pairwise_isCoprime cop]
    exact le_inf ((Ideal.span_singleton_le_iff_mem _).mpr hp)
      (le_iInf fun i => le_iInf fun _ => (Ideal.span_singleton_le_iff_mem _).mpr (over (σ i)))
  have lower : p ^ Module.finrank ℚ F ≤ Ideal.absNorm (∏ i, P i) := by
    rw [map_prod,← card,← Finset.card_univ,← Finset.prod_const]
    apply Finset.prod_le_prod
    intro i _
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (place (σ i)).ne_bot))
      ((nat_mem (σ i) _).mp (Ideal.absNorm_mem _))
  have dv := Ideal.absNorm_dvd_absNorm_of_le le
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,map_mul] at dv
  have pos := pow_pos (Fact.out : p.Prime).pos (Module.finrank ℚ F)
  have h := Nat.le_of_dvd pos dv
  have small := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ lower).trans (h.trans (one_mul _).ge)) pos
  have nz := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (le_antisymm small (Nat.one_le_iff_ne_zero.mpr nz)))

end
end ACSP.Auxiliary.EmbeddingPrime
