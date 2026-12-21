import ACSP.TheoremBExceptionalLattice
import ACSP.RegularMatrixGroup

/-! # The exceptional case in any faithful algebraic representation -/
namespace ACSP.Arithmetic
open Module Topology Hermitian NumberField IsDedekindDomain Cayley Cayley.Double
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing LocalAlbert
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group
open Detection Kernel Hermitian.QuaternionModel AmbientPlane.LocalActions
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

open scoped Cayley.Octonion
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (ξ : F →+* ℝ)


local notation "M" => Octonion.composition F
local notation "d" => albertWeight ξ
local notation "pos" => Octonion.positive (F := F)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "S" => albert_scalar M
local notation "T" => Composition.Tensor.completed M
local notation "b" => Module.finBasis F (space (weights d) S)
local notation "reg" => Composition.trace_regular (Fiber.anisotropic ξ pos)
local notation "ρ" => Fiber.diagonal T reg b

open scoped Quaternion
attribute [local instance] Composition.Subplane.ring
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation

open scoped Classical


open Principal
abbrev exceptionalSpace := space (weights (albertWeight ξ)) (albert_scalar (Octonion.composition F))

def exceptionalProduct (x y : exceptionalSpace ξ) := jordan x y

abbrev exceptionalGroup := productGroup F (exceptionalProduct ξ)

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (G : Subgroup (V ≃ₗ[F] V))
    (regG : regularIdentification F (LinearGroup.action G)
      (LinearGroup.action (exceptionalGroup ξ)))

set_option maxHeartbeats 7500000 in
include regG in
theorem exceptional_algebraic_group
    (central : ∀ z : Pl, AlbertRankCentrality M d ξ pos z)
    (spectral : Picard.PELRestriction F)
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ)
    (surfaces : ∀ (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)],
      (∀ ν : F →+* ℝ, ν a < 0) → ∃ (ball : Picard.BallCoordinates a ξ d)
        (tower : ball.AlgebraicTower),
        Picard.PELGeometricVanishing a ξ d spectral.spectrum (tower.groups art))
    (planes : ∀ (w : Pl) (odd : (2 : 𝓞 F) ∉ w.asIdeal)
        (A : Composition.Subplane M (algebraMap F (w.adicCompletion F))),
      FiniteIsometries.Affine.centrality (rowWeights d)
        A.toPair.model.a A.toPair.model.b ξ ∧
      GeometricTransfer (A.odd_at odd)
        ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ))
    (mp : Nat.card (metaplecticKernel (MonoidHom.prod ρ (RealFiber.diagonal M d reg))) = 2)
    {I : Type} [Fintype I] [DecidableEq I] (lattice : V ≃+ (I → ℚ)) :
    let C := (Principal.projection (LinearGroup.latticeRepresentation G lattice)).ker
    Nonempty (Kernel.Ab C ≃ₜ+ ZMod 2) ∧ Finite (Kernel.Ab C) := by
  intro C
  let c := rationalTower (finBasis F (exceptionalSpace ξ))
  have h := exceptional_lattice ξ central spectral art surfaces planes mp
    (exceptionalProduct ξ) (LinearEquiv.refl F _) (fun _ _ => rfl) c
  exact regG.order_two _ _ (LinearGroup.basisModel_defining G lattice)
    (LinearGroup.basisModel_defining (exceptionalGroup ξ) c) h.1

end
end ACSP.Arithmetic
