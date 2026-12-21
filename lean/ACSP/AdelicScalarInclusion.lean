import ACSP.OddPELAdelic
import ACSP.ExceptionalPrimes
import ACSP.IntegralAdeles

/-! # The natural inclusion of the finite adeles of Q -/
namespace ACSP.Picard.Sim.Away.Quadratic
open NumberField IsDedekindDomain Geometric Local Topology Filter
open scoped NumberField.AdeleRing TensorProduct Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] F
attribute [local instance] hausdorff
set_option maxHeartbeats 1100000

theorem under_cofinite (F : Type) [Field F] [NumberField F] :
    Tendsto (fun v : HeightOneSpectrum (𝓞 F) => v.under (𝓞 ℚ)) cofinite cofinite := by
  intro s hs
  change {v : HeightOneSpectrum (𝓞 F) | v.under (𝓞 ℚ) ∈ sᶜ}.Finite
  exact TwoLines.SplitPlaces.finite_above (F := ℚ) (L := F) (show sᶜ.Finite from hs)

theorem liftScalar_integral (v : HeightOneSpectrum (𝓞 F)) :
    Set.MapsTo (liftScalar v) ((v.under (𝓞 ℚ)).adicCompletionIntegers ℚ : Set _)
      (v.adicCompletionIntegers F : Set _) := by
  let u := v.under (𝓞 ℚ)
  let n := v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg (𝓞 ℚ)
  have inc : Continuous (liftScalar v) := (Hermitian.PrimeTopology.extend_under (K := ℚ) v).choose_spec.1
  have : v.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have eq : (fun x => ‖liftScalar v x‖) = (fun x : u.adicCompletion ℚ => ‖x‖ ^ n) := by
    apply (u.denseRange_algebraMap ℚ).equalizer inc.norm (continuous_norm.pow n)
    funext q
    change ‖liftScalar v (algebraMap ℚ (u.adicCompletion ℚ) q)‖ = _
    rw [show liftScalar v (algebraMap ℚ (u.adicCompletion ℚ) q) = _ from
      (Hermitian.PrimeTopology.extend_under (K := ℚ) v).choose_spec.2 q]
    exact FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap u v q
  intro x hx
  change Valued.v (liftScalar v x) ≤ 1
  change Valued.v x ≤ 1 at hx
  apply Valued.toNormedField.norm_le_one_iff.mp
  rw [show ‖liftScalar v x‖ = ‖x‖ ^ n from congrFun eq x]
  exact pow_le_one₀ (norm_nonneg _) (Valued.toNormedField.norm_le_one_iff.mpr hx)

def adelicScalar (F : Type) [Field F] [NumberField F] : (S) →+* 𝔸ᶠ[F] :=
  RestrictedProduct.mapAlongRingHom
    (fun u : P => u.adicCompletion ℚ) (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => v.under (𝓞 ℚ)) (under_cofinite F) liftScalar
    (Eventually.of_forall liftScalar_integral)

theorem adelicScalar_continuous (F : Type) [Field F] [NumberField F] :
    Continuous (adelicScalar F) :=
  RestrictedProduct.mapAlong_continuous
    (fun u : P => u.adicCompletion ℚ) (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => v.under (𝓞 ℚ)) (under_cofinite F) (fun v => liftScalar v)
    (Eventually.of_forall liftScalar_integral)
    (fun v => (Hermitian.PrimeTopology.extend_under (K := ℚ) v).choose_spec.1)

end
end ACSP.Picard.Sim.Away.Quadratic

