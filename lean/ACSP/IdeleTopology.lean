import ACSP.FiniteIdeles
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Openness of a continuous surjection onto the finite ideles -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter
open scoped NumberField.AdeleRing
noncomputable section

variable (F : Type) [Field F] [NumberField F]

theorem open_integral : IsOpen (integral F : Set 𝔸ᶠ[F]) := by
  let R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F
  let O := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (R v))
  have op : ∀ v, IsOpen (O v) := fun _ => Valued.isOpen_valuationSubring _
  have h := (RestrictedProduct.isOpenEmbedding_structureMap op).isOpen_range
  rw [RestrictedProduct.range_structureMap] at h
  exact h

theorem open_units : IsOpen ((integral F).units : Set 𝔸ᶠ[F]ˣ) :=
  ((open_integral F).preimage Units.continuous_val).inter
    ((open_integral F).preimage (Units.continuous_val.comp continuous_inv))

theorem locallyCompact : LocallyCompactSpace 𝔸ᶠ[F]ˣ :=
  (integral_units F).locallyCompactSpace_of_mem_nhds_of_group
    ((open_units F).mem_nhds (integral F).units.one_mem)

theorem separated : T2Space 𝔸ᶠ[F]ˣ := by
  let R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F
  let O := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (R v))
  let _ : T2Space 𝔸ᶠ[F] := inferInstanceAs (T2Space (RestrictedProduct R O cofinite))
  infer_instance

variable {F} {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SigmaCompactSpace H]

theorem open_norm (ν : H →* 𝔸ᶠ[F]ˣ) (ct : Continuous ν) (onto : Function.Surjective ν) :
    IsOpenMap ν := by
  let _ := locallyCompact F
  let _ := separated F
  exact ν.isOpenMap_of_sigmaCompact onto ct

end
end ACSP.FiniteIdeles
