import ACSP.AlbertFiniteAdeles
import ACSP.AlbertLocalCoordinates

/-! # The rational tests defining the Albert adelic coordinates -/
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


def retract : Mat V →ₗ[F] J :=
  ((space (weights d) S).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (space (weights d) S).injective_subtype)).choose

omit [NumberField F] [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V] in
theorem retract_value (x : J) : retract x.val = x :=
  LinearMap.congr_fun ((space (weights d) S).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (space (weights d) S).injective_subtype)).choose_spec x

def coordinates : LocalCoordinates (L := groups T nd b) (d := d) (S := S) (diagonal T nd b) where
  I := Idx
  test j := (j.1,b j.2.2,(b.coord j.2.1).comp retract)
  entries v := LocalAlbert.entries ((T v).basis nd b)
  closed v := LocalAlbert.entries_closed ((T v).basis nd b)
  integral := Eventually.of_forall fun _ _ => Iff.rfl
  rational g v j := by
    refine (local_entry T nd b v g j).trans ?_
    rw [LinearMap.comp_apply,retract_value]
    rfl

def identify (v : Pl) : (groups T nd b).G v ≃ₜ* (T v).points d :=
  ContinuousMulEquiv.refl _

end Fiber
end
end ACSP.Cayley.Double
