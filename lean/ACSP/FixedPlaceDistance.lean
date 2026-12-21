import ACSP.SelmerNorm
import ACSP.UnderCompletion

/-! # At a fixed place, conjugates have equal distance to the base completion -/
namespace ACSP.SquareClasses
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
open TwoLines.PrimeGenerator
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Pr" => HeightOneSpectrum (𝓞 L)

variable [Algebra F L]
open Hermitian

theorem fixed_distance (σ : L ≃+* L) (fix : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x)
    (w : Pr) (same : conjugatePrime σ w = w)
    (f : (w.under (𝓞 F)).adicCompletion F →+* w.adicCompletion L) (ct : Continuous f)
    (base : ∀ a : F, f (algebraMap F _ a) = algebraMap L _ (algebraMap F L a)) (x : L)
    (t : (w.under (𝓞 F)).adicCompletion F) :
    ‖algebraMap L (w.adicCompletion L) (σ x) - f t‖ =
    ‖algebraMap L (w.adicCompletion L) x - f t‖ := by
  let i := algebraMap L (w.adicCompletion L)
  have eq (y : L) : ‖i (σ y)‖ = ‖i y‖ := by
    by_cases hy : y = 0
    · simp [hy]
    have h := conjugate_ord σ w (Units.mk0 y hy)
    rw [same] at h
    have hv := congrArg (fun z : Multiplicative ℤ => (z : WithZero (Multiplicative ℤ)))
      (Multiplicative.toAdd.injective h)
    rw [valuationOfNeZero_eq,valuationOfNeZero_eq] at hv
    have e : Valued.v (i (σ y)) = Valued.v (i y) :=
      (w.valuedAdicCompletion_eq_valuation' (σ y)).trans
        (hv.trans (w.valuedAdicCompletion_eq_valuation' y).symm)
    exact le_antisymm (Valued.toNormedField.norm_le_iff.mpr e.le)
      (Valued.toNormedField.norm_le_iff.mpr e.ge)
  refine (denseRange_algebraMap F (w.under (𝓞 F))).induction_on
    (p := fun z => ‖i (σ x) - f z‖ = ‖i x - f z‖) t ?_ ?_
  · exact isClosed_eq (continuous_const.sub ct).norm (continuous_const.sub ct).norm
  intro a
  rw [base]
  have h := eq (x - algebraMap F L a)
  rw [map_sub,fix,map_sub,map_sub] at h
  exact h

end
end ACSP.SquareClasses

