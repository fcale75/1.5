import ACSP.RestrictionMatrixEntries
import ACSP.AlbertIntegralTransfer

/-! # An integral matrix model for the Albert automorphism group -/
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


open Levels Arithmetic.Principal Kernel Detection
open scoped Classical
local notation "L" => groups T nd b
local notation "δ" => diagonal T nd b

local notation "U" => LocalGroups.Box.level (integralBox T nd b)
local notation "Δ" => lattice (diagonal T nd b) (LocalGroups.Box.level (integralBox T nd b))
local notation "m₀" => MonoidHom.comp (rationalMatrix b) (Subgroup.subtype
  (lattice (diagonal T nd b) (LocalGroups.Box.level (integralBox T nd b))))

local notation "cp" => LocalGroups.Box.level_compact (integralBox T nd b)
local notation "A" => MatrixLevels.action (matrixLevels T nd b)



local notation "J₀" => (Free.ChooseBasisIndex ℤ (𝓞 F) × I)

def restrictedCoordinates (g : Γ) (a : Positions (J₀)) : ℚ :=
  restrictedEntry (rationalMatrix b (if a.1 then g⁻¹ else g)) a.2.1 a.2.2

theorem restricted_agree (g : Δ) :
    restrictedCoordinates b g.val = rationalValues (Principal.entries A g) := by
  funext ⟨c,i,k⟩
  cases c
  · exact restricted_action m₀ (matrixLevels T nd b).rational_integral g i k
  exact restricted_action m₀ (matrixLevels T nd b).rational_integral g⁻¹ i k

def integralModel : Principal.IntegralModel (Δ).subtype A where
  injective := (Δ).subtype_injective
  coords := restrictedCoordinates b
  agree := restricted_agree T nd b
  integral := by
    intro g h
    have hg : g ∈ Δ := (integral_iff T nd b g).mpr
      ⟨restricted_integral _ (fun i k => h (false,i,k)),
        restricted_integral _ (fun i k => h (true,i,k))⟩
    exact ⟨⟨g,hg⟩,rfl⟩

theorem models_of_integer {P Q : Prop} (h : integerConclusion T nd b P Q) (q : Q) :
    ModelOrderTwo (integralModel T nd b) :=
  (model_order_two_iff _).mpr (h.2 q).1

end Fiber
end
end ACSP.Cayley.Double
