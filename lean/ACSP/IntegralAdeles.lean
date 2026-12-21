import ACSP.IdeleClasses
import ACSP.CompletedResidue
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.NumberTheory.NumberField.FiniteAdeleRing

/-! # The unit subgroup of the integral finite adeles -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem local_compact (v : Pl) : CompactSpace (v.adicCompletionIntegers F) := by
  let O := v.adicCompletionIntegers F
  have closed : IsClosed (O : Set (v.adicCompletion F)) := Valued.isClosed_integer _
  have complete : CompleteSpace O := IsClosed.completeSpace_coe (s := (O : Set (v.adicCompletion F)))
  have finite : Finite (IsLocalRing.ResidueField O) :=
    Finite.of_surjective (LocalHamilton.residueEquiv v) (LocalHamilton.residueEquiv v).surjective
  exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K := v.adicCompletion F)).mpr
    ⟨complete,inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers F)),finite⟩

theorem proper (v : Pl) : ProperSpace (v.adicCompletion F) :=
  Valued.integer.properSpace_iff_compactSpace_integer.mpr (local_compact v)

def integral (F : Type) [Field F] [NumberField F] : Submonoid 𝔸ᶠ[F] where
  carrier := {a | ∀ v, a v ∈ v.adicCompletionIntegers F}
  one_mem' := fun v => (v.adicCompletionIntegers F).one_mem
  mul_mem' := fun {x y} hx hy v => (v.adicCompletionIntegers F).mul_mem (x v) (y v) (hx v) (hy v)

theorem compact_integral (F : Type) [Field F] [NumberField F] :
    IsCompact (integral F : Set 𝔸ᶠ[F]) := by
  let R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F
  let O := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (R v))
  let _ : ∀ v, CompactSpace (O v) := fun v => local_compact v
  have cp := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := R) (A := O) (𝓕 := cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at cp
  exact cp

theorem integral_units (F : Type) [Field F] [NumberField F] :
    IsCompact ((integral F).units : Set 𝔸ᶠ[F]ˣ) := by
  let _ : T1Space 𝔸ᶠ[F] := by
    let R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F
    let O := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (R v))
    exact inferInstanceAs (T1Space (RestrictedProduct R O cofinite))
  exact Submonoid.units_isCompact (compact_integral F)

end
end ACSP.FiniteIdeles
