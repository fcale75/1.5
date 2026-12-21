import ACSP.AffineMetaplectic
import ACSP.MetaplecticKernelH2
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The exact order needed from the all-place metaplectic theorem

Over a totally real field the dual of the roots of unity has order two.
It suffices to supply the order of the kernel on Borel H². -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Hermitian.ScalarPoints.Equations
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "M" => groups B d
local notation "T" => factors B d
local notation "A" => 𝔸ᶠ[F]

open Kernel
namespace Affine
variable (a b : F)


variable [IsTotallyReal F]

def restrictionOrder : Prop :=
  2 ≤ Fintype.card I → ScalarPoints.AffineForm a b d → ScalarPoints.GeometricTypeC a b d →
    letI := TopologicalSpace.induced (entries (R := A) a b d) inferInstance
    letI : ∀ τ, TopologicalSpace (arch d a b τ) := realTopology d a b
    Nat.card (metaplecticKernel (allPlaces d a b)) = 2

theorem dual_iff_two {R G : Type} [Group R] [Group G] [TopologicalSpace G] (ρ : R →* G) :
    Nonempty (MeasurableMeta ρ ≃+ RootDual F) ↔ Nat.card (metaplecticKernel ρ) = 2 := by
  constructor
  · rintro ⟨e⟩
    exact (Nat.card_congr ((metaEquiv ρ).symm.trans e).toEquiv).trans (real_root_dual F)
  intro h
  exact ⟨(metaEquiv ρ).trans (addEquivOfPrimeCardEq h (real_root_dual F))⟩

theorem metaplectic_iff_order : metaplectic d a b ↔ restrictionOrder d a b := by
  unfold metaplectic restrictionOrder
  simp only [dual_iff_two (F := F)]

end Affine
end
end ACSP.Arithmetic.FiniteIsometries
