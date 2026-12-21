import ACSP.AlbertIntegralModel
import ACSP.AlbertProductEquiv
import ACSP.RationalTowerBasis
import ACSP.LinearGroupLattice

/-! # An arbitrary rational lattice in an Albert algebra -/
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

open Arithmetic.Principal
open scoped Classical
variable {W : Type} [AddCommGroup W] [Module F W]
    (μ : W → W → W) (e : W ≃ₗ[F] space (weights d) S)
    (p : ∀ x y, e (μ x y) = jordan (e x) (e y))
local notation "α" => productEquiv μ e p
local notation "X" => integralModel T nd b
local notation "G" => productGroup F μ
set_option maxHeartbeats 1400000

theorem product_model :
    modelsAction (LinearGroup.action (G)) ((X).transport (α)) := by
  apply modelsAction.of_entries (e.toAddEquiv.trans (rationalTower b))
  funext g a
  let r := if a.1 then g⁻¹ else g
  have eq : (if a.1 then ((α) g)⁻¹ else (α) g) = (α) r := by
    unfold r
    split <;> simp
  change restrictedCoordinates b ((α) g) a = rationalTower b
    (e (r.val (e.symm ((rationalTower b).symm (Pi.single a.2.2 1))))) a.2.1
  rw [restrictedCoordinates,eq]
  exact (rationalTower_entry b ((α) r).val a.2.1 a.2.2).symm

include e p in
theorem product_order (h : ModelOrderTwo (X)) : ActionOrderTwo (LinearGroup.action (G)) := by
  apply (product_model T nd b μ e p).order_two
  apply (model_order_two_iff _).mpr
  exact (model_order_two_iff _).mp h

end Fiber
end
end ACSP.Cayley.Double
