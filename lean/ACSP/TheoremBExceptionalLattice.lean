import ACSP.AlbertGeometricLattice
import ACSP.OctonionDefinite
import ACSP.RealNarrowMap

/-! # The exceptional case with a fixed octonion algebra and a single negative sign -/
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

def albertWeight := (QuadraticForms.singleNegative_exists ξ).choose

omit [IsTotallyReal F] in
theorem albertWeight_sign : QuadraticForms.singleNegative ξ (albertWeight ξ) :=
  (QuadraticForms.singleNegative_exists ξ).choose_spec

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

set_option maxHeartbeats 7200000 in
theorem exceptional_lattice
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
    {W : Type} [AddCommGroup W] [Module F W] (μ : W → W → W)
    (e : W ≃ₗ[F] space (weights d) (albert_scalar M))
    (prod : ∀ x y, e (μ x y) = jordan (e x) (e y))
    {I : Type} [Fintype I] [DecidableEq I] (lattice : W ≃+ (I → ℚ)) :
    let C := (Principal.projection (Principal.LinearGroup.latticeRepresentation
      (productGroup F μ) lattice)).ker
    Nonempty (Kernel.Ab C ≃ₜ+ ZMod 2) ∧ Finite (Kernel.Ab C) := by
  exact albert_geometric_lattice M d ξ pos (Octonion.dimension F)
    (albertWeight_sign ξ).1 (albertWeight_sign ξ).2 central spectral art surfaces planes mp
    μ e prod lattice

end
end ACSP.Arithmetic
