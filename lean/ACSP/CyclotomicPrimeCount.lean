import ACSP.IdealPrimePart
import ACSP.ExceptionalPrimes

/-! # Degree-one primes in a field containing a primitive root of unity -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
variable {L : Type} [Field L] [NumberField L] [Algebra K L]
local notation "Pr" => HeightOneSpectrum (𝓞 L)

theorem over_degree (v : Pl) (T : Finset Pr) (h : ∀ q ∈ T, q.under (𝓞 K) = v) :
    T.card ≤ Module.finrank K L := by
  let P := v.asIdeal
  have : P.IsPrime := v.isPrime
  let S := P.primesOver (𝓞 L)
  have maps : ∀ w ∈ T, w.asIdeal ∈ S := by
    intro w hw
    exact ⟨w.isPrime,(Ideal.liesOver_iff _ _).mpr
      (congrArg HeightOneSpectrum.asIdeal (h w hw).symm)⟩
  have le : T.card ≤ Fintype.card S := by
    rw [← (IsDedekindDomain.primesOver_finite P (𝓞 L)).card_toFinset]
    apply Finset.card_le_card_of_injOn HeightOneSpectrum.asIdeal _ HeightOneSpectrum.asIdeal_injective.injOn
    exact fun w hw => (Set.Finite.mem_toFinset _).mpr (maps w hw)
  refine le.trans ?_
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,← Ideal.sum_ramification_inertia_eq_finrank P,
    ← Finset.card_univ,Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun q _ => ?_
  have : q.val.IsPrime := q.property.1
  exact Nat.mul_pos (q.val.ramificationIdx_pos (𝓞 K)) (q.val.inertiaDeg_pos (𝓞 K))

theorem degree_one_norm (K : Type) [Field K] [NumberField K] [Algebra K L]
    (w : Pr) (hw : degreeOne w) :
    (w.under (𝓞 K)).asIdeal.absNorm = w.asIdeal.absNorm := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
  have h := Ideal.inertiaDeg_below_dvd (R := ℤ) (w.under (𝓞 K)).asIdeal w.asIdeal
  rw [hw.2.1] at h
  rw [norm_prime,norm_prime,TwoLines.SplitPlaces.below_under,Nat.eq_one_of_dvd_one h,hw.2.1]

omit [Algebra K L] in
theorem cyclo_degree_one {p : ℕ} (hp : p ≠ 0) {ζ : L} (root : IsPrimitiveRoot ζ p)
    (w : Pr) (hw : degreeOne w) (gt : p < below w) : (w.asIdeal.absNorm : ZMod p) = 1 := by
  obtain ⟨prime,e,_,_⟩ := hw.2.2.1
  let f := e.toRingHom.comp (algebraMap L (w.adicCompletion L))
  have d := FiniteIdeles.Progression.residue_order hp gt (root.map_of_injective f.injective)
  have a : ((below w - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr d
  rw [Nat.cast_sub (below_prime w).one_le,Nat.cast_one,sub_eq_zero] at a
  rw [norm_prime,hw.2.1,pow_one,a]

end
end ACSP.PrimeSeries
