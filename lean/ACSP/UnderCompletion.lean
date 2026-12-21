import ACSP.CompletionComparison
import ACSP.LocalBlockIntegral

/-!
# The multiplier at a finite place of the ground field

For w over v, the absolute value at w restricts to a positive
power of the one at v. Extend the map of fields to the completions.
-/
namespace ACSP.Hermitian.PrimeTopology
open NumberField IsDedekindDomain
noncomputable section
variable {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 F))
local notation "v" => w.under (𝓞 K)
local notation "Kv" => IsDedekindDomain.HeightOneSpectrum.adicCompletion K (w.under (𝓞 K))
local notation "Fw" => w.adicCompletion F

theorem extend_under :
    ∃ f : Kv →+* Fw, Continuous f ∧
      ∀ x, f (algebraMap K Kv x) = algebraMap F Fw (algebraMap K F x) := by
  let i := algebraMap K Kv
  let j := (algebraMap F Fw).comp (algebraMap K F)
  let n := w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K)
  have pos : n ≠ 0 := (mul_pos (w.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.asIdeal.inertiaDeg_pos (𝓞 K))).ne'
  have : w.asIdeal.LiesOver (v).asIdeal := ⟨rfl⟩
  have eq (x : K) : ‖j x‖ = ‖i x‖ ^ n :=
    FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (v) w x
  obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (v).ne_bot
  have lt : ‖i (algebraMap (𝓞 K) K a)‖ < 1 := (FinitePlace.norm_lt_one_iff_mem K (v) a).mpr ha
  refine extension i j ((v).denseRange_algebraMap K) ?_ _
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ne) ?_
  · intro x y h
    rw [eq,eq]
    exact pow_lt_pow_left₀ h (norm_nonneg _) pos
  rw [eq]
  exact pow_lt_one₀ (norm_nonneg _) lt pos

end
end ACSP.Hermitian.PrimeTopology
