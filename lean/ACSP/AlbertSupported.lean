import ACSP.AlbertRationalPair
import ACSP.AlbertLocalDensity
import ACSP.SupportedDensity

/-! # A noncentral reflection supported at any prescribed finite place -/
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

open Detection Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] Composition.Subplane.ring

variable [IsTotallyReal F] {w z : HeightOneSpectrum (𝓞 F)}
local notation "ρ" => diagonal T nd b
local notation "H" => LocalGroups.H (groups T nd b)



open Hermitian.QuaternionModel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation

local notation "L" => groups T nd b
variable (P : Composition.Subplane M (algebraMap F (w.adicCompletion F)))
    (dim : finrank F V = 8) {ξ : F →+* ℝ}
    (norm : P.toPair.model.NormTheorem) (neg : ξ d.val < 0)

set_option maxHeartbeats 2500000 in
omit [IsTotallyReal F] in
include dim norm neg in
theorem supported_reflection (z : Pl) :
    let a := reflection (weight d z) (T z).starLaw
    a ∉ Subgroup.center ((T z).points d) ∧
      ((L).factor z).incl a ∈ closure (Set.range ρ) := by
  let f := (T z).e
  let dc := weight_val d z
  let m := P.models f dim ((T z).dim.symm.trans dim) nd
  let B := (P.toPair.extend f).model
  let W := m.localModel
  let a := reflection (weight d z) (T z).starLaw
  have axisEq : W.subgroup B (weight d z) (T z).starLaw (axis (weight d z)) = a :=
    W.unique_axis B (reflection_axis _ _)
  refine ⟨fun h => axis_noncentral B W (T z).starLaw (weight d z) ?_,?_⟩
  · rw [axisEq]
    exact h
  let e := identify T nd b z
  let v := ((L).factor z).identify e.toMulEquiv
  let E := coordinates T nd b
  obtain ⟨η,ct,diag,fac⟩ := P.inclusion f dc m (T z).dim nd LocalAlbert.induced v
    (e.continuous.comp ((L).projection z)) ρ rfl E.adelic (E.supported z e.toMulEquiv) norm neg
  have sub : Set.range η ⊆ closure (Set.range ρ) := by
    rintro _ ⟨x,rfl⟩
    refine (P.columns_dense norm neg).induction_on (p := fun y => η y ∈ closure (Set.range ρ))
      x (isClosed_closure.preimage ct) ?_
    intro y
    exact subset_closure ⟨_,diag y⟩
  have hit := fac (axis (weight d z))
  rw [axisEq] at hit
  exact sub ⟨_,hit⟩

end Fiber
end
end ACSP.Cayley.Double
