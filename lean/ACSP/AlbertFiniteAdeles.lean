import ACSP.AlbertFiber
import ACSP.PlaneEntries

/-! # The restricted product of the actual local automorphism groups -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian Filter NumberField IsDedekindDomain Arithmetic
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "J" => space (weights d) S
local notation "Γ" => automorphisms (weights d) S
open scoped LocalAlbert

namespace Fiber
open Arithmetic.AmbientPlane.LocalActions
variable {I : Type} [Fintype I] [DecidableEq I]
    (T : ∀ v : HeightOneSpectrum (𝓞 F), Fiber M v)
    (nd : M.Nondegenerate) (b : Basis I F (space (weights d) S))
local notation "Idx" => Bool × I × I


def groups : LocalGroups Pl where
  G v := (T v).points d
  tg _ := LocalAlbert.group
  haus v := (LocalAlbert.embedding ((T v).basis nd b)).t2Space
  td v := LocalAlbert.disconnected ((T v).basis nd b)
  sc v := (LocalAlbert.entries_closed ((T v).basis nd b)).sigmaCompactSpace
  K v := (T v).level nd b
  compact v := (T v).level_compact nd b

def coefficient (g : Γ) (i : Idx) :=
  b.coord i.2.1 ((oriented g i.1).val (b i.2.2))

theorem local_entry (v : Pl) (g : Γ) (j : Idx) :
    LocalAlbert.entries ((T v).basis nd b) ((T v).loc nd d S g) j =
      algebraMap F (v.adicCompletion F) (coefficient b g j) := by
  rcases j with ⟨t,i,j⟩
  cases t
  · exact (T v).loc_entry nd b g i j
  change LocalAlbert.mat ((T v).basis nd b) ((T v).loc nd d S g)⁻¹ i j = _
  rw [← map_inv]
  exact (T v).loc_entry nd b g⁻¹ i j

theorem integral (g : Γ) :
    ∀ᶠ v in cofinite, (T v).loc nd d S g ∈ (groups T nd b).K v := by
  have h : ∀ᶠ v : Pl in cofinite, ∀ j : Idx,
      algebraMap F (v.adicCompletion F) (coefficient b g j) ∈ v.adicCompletionIntegers F :=
    eventually_all.mpr fun j => (algebraMap F 𝔸ᶠ[F] (coefficient b g j)).eventually
  filter_upwards [h] with v hv
  intro j
  exact (local_entry T nd b v g j).symm ▸ hv j

def diagonal : Γ →* (groups T nd b).H where
  toFun g := RestrictedProduct.mk (fun v => (T v).loc nd d S g) (integral T nd b g)
  map_one' := by
    apply RestrictedProduct.ext
    exact fun v => map_one ((T v).loc nd d S)
  map_mul' g h := by
    apply RestrictedProduct.ext
    exact fun v => map_mul ((T v).loc nd d S) g h

end Fiber
end
end ACSP.Cayley.Double
