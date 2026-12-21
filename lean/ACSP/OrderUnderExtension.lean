import ACSP.SelmerSquareOrder
import ACSP.SplitPrimeMass
import ACSP.ConjugateGenerator
import ACSP.BinaryNormCount

/-! # Valuations under conjugation and extension of scalars -/
namespace ACSP.SquareClasses
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
open TwoLines.PrimeGenerator
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Pr" => HeightOneSpectrum (𝓞 L)

theorem conjugate_ord (σ : L ≃+* L) (w : Pr) (x : Lˣ) :
    ord w (Units.map σ.toMonoidHom x) = ord (conjugatePrime σ w) x := by
  let τ := RingOfIntegers.mapRingEquiv σ
  let q := conjugatePrime σ w
  have eq (n : ℕ) : q.asIdeal^n = Ideal.comap τ.toRingHom (w.asIdeal^n) := by
    have u : Ideal.map τ.toRingHom q.asIdeal = w.asIdeal :=
      Ideal.map_comap_of_surjective τ.toRingHom τ.surjective _
    rw [← u,← Ideal.map_pow,Ideal.comap_map_of_bijective τ.toRingHom τ.bijective]
  have aux (a : 𝓞 L) : w.intValuation (τ a) = q.intValuation a := by
    by_cases ha : a = 0
    · simp [ha]
    have iff (n : ℕ) : w.intValuation (τ a) ≤ WithZero.exp (-(n:ℤ)) ↔
        q.intValuation a ≤ WithZero.exp (-(n:ℤ)) := by
      rw [intValuation_le_pow_iff_mem,intValuation_le_pow_iff_mem,eq]
      rfl
    apply le_antisymm
    · rw [q.intValuation_eq_exp_neg_multiplicity ha]
      exact (iff _).mpr (q.intValuation_eq_exp_neg_multiplicity ha).le
    have hn := (map_ne_zero_iff τ τ.injective).mpr ha
    rw [w.intValuation_eq_exp_neg_multiplicity hn]
    exact (iff _).mp (w.intValuation_eq_exp_neg_multiplicity hn).le
  have val (a : L) : w.valuation L (σ a) = q.valuation L a := by
    obtain ⟨b,c,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 L) a
    have map (b : 𝓞 L) : σ (algebraMap (𝓞 L) L b) = algebraMap (𝓞 L) L (τ b) := rfl
    rw [map_div₀,map,map,map_div₀,map_div₀,valuation_of_algebraMap,valuation_of_algebraMap,
      valuation_of_algebraMap,valuation_of_algebraMap,aux,aux]
  unfold ord
  apply congrArg Multiplicative.toAdd
  apply WithZero.coe_injective
  rw [valuationOfNeZero_eq,valuationOfNeZero_eq]
  exact val x.val

variable [Algebra F L]

omit [NumberField F] [NumberField L] in
theorem under_conjugate (σ : L ≃+* L) (fix : ∀ a : F, σ (algebraMap F L a) = algebraMap F L a)
    (w : Pr) : (conjugatePrime σ w).under (𝓞 F) = w.under (𝓞 F) := by
  apply HeightOneSpectrum.asIdeal_injective
  ext a
  change RingOfIntegers.mapRingEquiv σ (algebraMap (𝓞 F) (𝓞 L) a) ∈ w.asIdeal ↔
    algebraMap (𝓞 F) (𝓞 L) a ∈ w.asIdeal
  rw [show RingOfIntegers.mapRingEquiv σ (algebraMap (𝓞 F) (𝓞 L) a) =
    algebraMap (𝓞 F) (𝓞 L) a from Subtype.ext (fix a.val)]

theorem ord_under {w : Pr} {v : Pl} (over : w.under (𝓞 F) = v)
    (unr : w.asIdeal.ramificationIdx (𝓞 F) = 1) (x : Fˣ) :
    ord w (Units.map (algebraMap F L).toMonoidHom x) = ord v x := by
  have : w.asIdeal.LiesOver v.asIdeal := (Ideal.liesOver_iff _ _).mpr
    (congrArg HeightOneSpectrum.asIdeal over.symm)
  unfold ord
  apply congrArg Multiplicative.toAdd
  apply WithZero.coe_injective
  rw [valuationOfNeZero_eq,valuationOfNeZero_eq]
  change w.valuation L (algebraMap F L x.val) = _
  rw [← valuation_liesOver L v w,Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot,unr,pow_one]

omit [NumberField F] [NumberField L] in
theorem above (v : Pl) : ∃ w : Pr, w.under (𝓞 F) = v := by
  obtain ⟨q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) v.asIdeal
  let w := (PrimeSeries.aboveEquiv (L := L) v).symm q
  exact ⟨w.val,w.property⟩

end
end ACSP.SquareClasses

