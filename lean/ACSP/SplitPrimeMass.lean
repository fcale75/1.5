import ACSP.NormCharacterField

/-! # Counting the primes above a completely split prime -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
local notation "Pr" => HeightOneSpectrum (𝓞 L)

def aboveEquiv (v : Pl) : {w : Pr // w.under (𝓞 K) = v} ≃ v.asIdeal.primesOver (𝓞 L) where
  toFun w := ⟨w.val.asIdeal,w.val.isPrime,(Ideal.liesOver_iff _ _).mpr
    (congrArg HeightOneSpectrum.asIdeal w.property.symm)⟩
  invFun Q := by
    have : Q.val.LiesOver v.asIdeal := Q.property.2
    exact ⟨⟨Q.val,Q.property.1,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.val⟩,
      HeightOneSpectrum.asIdeal_injective (Ideal.over_def Q.val v.asIdeal).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem unramified_under (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ w : HeightOneSpectrum (𝓞 L),
      w.under (𝓞 K) = v → w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have ne : differentIdeal (𝓞 K) (𝓞 L) ≠ 0 := differentIdeal_ne_bot
  filter_upwards [((Ideal.finite_factors ne).image
    (HeightOneSpectrum.under (𝓞 K))).compl_mem_cofinite] with v hv
  intro w he
  have : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := not_dvd_differentIdeal_iff.mp
    (fun h => hv ⟨w,h,he⟩)
  exact w.asIdeal.ramificationIdx_eq_one (𝓞 K)

def aboveMass (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) :=
  ∑' w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v}, mass s w.val.asIdeal

theorem above_sum (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {s : ℝ} (hs : 1 < s) :
    HasSum (aboveMass K L s) (primes L s) := by
  let e := Equiv.sigmaFiberEquiv
    (HeightOneSpectrum.under (𝓞 K) : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K))
  have h := e.hasSum_iff.mpr (mass_primes L hs).hasSum
  exact h.sigma fun v => (h.summable.sigma_factor v).hasSum

theorem split_mass (v : Pl) (s : ℝ)
    (unr : ∀ w : Pr, w.under (𝓞 K) = v → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (deg : ∀ w : Pr, w.under (𝓞 K) = v → w.asIdeal.inertiaDeg (𝓞 K) = 1) :
    aboveMass K L s v = (Module.finrank K L : ℝ) * mass s v.asIdeal := by
  have eq (w : {w : Pr // w.under (𝓞 K) = v}) : mass s w.val.asIdeal = mass s v.asIdeal := by
    have : w.val.asIdeal.LiesOver v.asIdeal := (Ideal.liesOver_iff _ _).mpr
      (congrArg HeightOneSpectrum.asIdeal w.property.symm)
    rw [mass,mass,← Ideal.absNorm_pow_inertiaDeg v.asIdeal,deg _ w.property,pow_one]
  have card : Module.finrank K L = Nat.card ({w : Pr // w.under (𝓞 K) = v}) := by
    rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal,
      Nat.card_congr (aboveEquiv v),Nat.card_eq_fintype_card,← Finset.card_univ,Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro q _
    let w := (aboveEquiv (L := L) v).symm q
    exact show w.val.asIdeal.ramificationIdx (𝓞 K) * w.val.asIdeal.inertiaDeg (𝓞 K) = 1 by
      rw [unr _ w.property,deg _ w.property,mul_one]
  simp only [aboveMass,eq,tsum_const,nsmul_eq_mul,card]

end
end ACSP.PrimeSeries
