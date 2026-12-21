import ACSP.AlbertArithmeticComparison

/-! # Centrality for the arithmetic completion of the rational Albert group

The hypothesis is phrased in terms of rational matrices, their inverses,
and finite-index subgroups of the group integral outside z. -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian Filter NumberField IsDedekindDomain Arithmetic
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group Picard.Sim.Away.hausdorff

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


open Levels Arithmetic.Principal Arithmetic.FiniteIsometries
open scoped Classical
local notation "L" => groups T nd b
local notation "δ" => diagonal T nd b



local notation "A" => 𝔸ᶠ[F]
local notation "coord" => FiniteCoordinates.entries (LocalCoordinates.adelic (coordinates T nd b))
variable (z : HeightOneSpectrum (𝓞 F))
set_option maxHeartbeats 2000000

local notation "H" => MonoidHom.range (Detection.Factor.incl (LocalGroups.factor (groups T nd b) z))
local notation "U" => LocalGroups.Box.level (integralBox T nd b)

def rationalCentrality : Prop :=
  ∀ Δ : Subgroup Γ, (Δ : Set Γ) = outsideLevel b z 1 →
  ∀ {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [LocallyCompactSpace E] (i : Γ →* E),
    DenseRange i → ArithmeticBasis Δ i →
    ∀ x : E, (∀ n, x ∈ closure (i '' outsideLevel b z n)) → x ∈ Subgroup.center E

theorem away_of_rational (h : rationalCentrality b z) : CentralAway (δ) z := by
  let _ := ((L).factor z).normal
  have : IsClosed ((H) : Set (L).H) := away_closed T nd b z
  have cp := (integralBox T nd b).level_compact
  have := away_disconnected (U) (H) cp
  let W := awayLevel (U) (H)
  let f := (QuotientGroup.mk' (H)).comp (δ)
  have cw : IsCompact (W : Set ((L).H ⧸ (H))) :=
    cp.image (show Continuous (QuotientGroup.mk' (H)) from QuotientGroup.continuous_mk)
  have := arithmetic_locally_compact f W cw
  refine ⟨U,cp,?_⟩
  intro x hx
  exact h (lattice f W) (away_lattice_eq T nd b z) (j f W) (rational_dense _ _)
    (arithmetic_basis f W cw) x ((away_kernel_eq T nd b z x).mp hx)

end Fiber
end
end ACSP.Cayley.Double
