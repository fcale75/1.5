import ACSP.AlbertCoordinates
import ACSP.AdelicCountable
import ACSP.ColumnFactor

/-!
# Ambient coordinates from local matrices

Take finitely many rational coordinates of the action and its
inverse. Locally these are closed embeddings, and almost everywhere
the compact subgroup is defined by integrality of the entries.
-/
namespace ACSP.Cayley.Double
open Matrix Arithmetic Arithmetic.Adelic Hermitian Hermitian.QuaternionModel NumberField
open Arithmetic.AmbientPlane.LocalActions Detection Topology IsDedekindDomain
open scoped Matrix NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] {d : Fˣ} {S : ScalarStar F V}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Γ" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "idx" => Bool × J × (Mat V →ₗ[F] F)

open Filter TopologicalSpace
local notation "Pl" => HeightOneSpectrum (𝓞 F)
structure LocalCoordinates (ρ : Γ →* L.H) where
  I : Type
  [finite : Finite I]
  test : I → idx
  entries : ∀ w : Pl, L.G w → I → w.adicCompletion F
  closed : ∀ w, IsClosedEmbedding (entries w)
  integral : ∀ᶠ w in cofinite, ∀ g, g ∈ L.K w ↔ ∀ i, entries w g i ∈ w.adicCompletionIntegers F
  rational : ∀ (x : Γ) w i, entries w (ρ x w) i =
    algebraMap F (w.adicCompletion F) ((test i).2.2 ((oriented x (test i).1).val (test i).2.1).val)

attribute [instance] LocalCoordinates.finite

namespace LocalCoordinates
variable {ρ : automorphisms (weights d) S →* L.H}
    (C : LocalCoordinates (d := d) (S := S) (L := L) ρ)

def adelic : FiniteCoordinates (d := d) (S := S) ρ where
  I := C.I
  test := C.test
  entries := L.coordinates (R := fun v : Pl => v.adicCompletion F) C.entries
    (O := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) C.integral
  closed := L.coordinates_closed (R := fun v : Pl => v.adicCompletion F)
    (O := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    C.entries C.integral C.closed (fun _ => Valued.isOpen_valuationSubring _)
  rational x i := by
    apply FiniteAdeleRing.ext
    exact fun w => C.rational x w i

theorem supported {U : Type} [Group U] (z : Pl) (e : L.G z ≃* U) :
    C.adelic.Supported z ((L.factor z).identify e) := by
  intro a h
  apply RestrictedProduct.ext
  intro w
  have eq : ((L.factor z).identify e).incl (((L.factor z).identify e).proj a) =
      (L.factor z).incl ((L.factor z).proj a) := by
    change (L.factor z).incl (e.symm (e _)) = _
    rw [MulEquiv.symm_apply_apply]
  rw [eq]
  change (L.factor w).proj a = (L.factor w).proj ((L.factor z).incl _)
  by_cases ne : w = z
  · subst w
    rw [(L.factor z).left]
  rw [L.disjoint ne]
  exact (C.closed w).injective (funext fun j => h w ne j)

include C in
theorem second (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)) :
    SecondCountableTopology L.H := by
  apply L.second U cp
  intro w
  exact (C.closed w).isEmbedding.secondCountableTopology

end LocalCoordinates
end
end ACSP.Cayley.Double
