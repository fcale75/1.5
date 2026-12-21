import ACSP.TheoremBEtaleTower
import ACSP.GeometricConstituent
import ACSP.AlbertProductModel

/-! # Theorem B on the automorphism group of an Albert algebra with a chosen presentation -/


namespace ACSP.Arithmetic
open Module Topology Hermitian NumberField IsDedekindDomain Cayley Cayley.Double
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing LocalAlbert
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group
open Detection Kernel Hermitian.QuaternionModel AmbientPlane.LocalActions
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {F V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V) (d : Fˣ)
    (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : V, x ≠ 0 → 0 < ν (M.norm x))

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

set_option maxHeartbeats 5400000 in
theorem albert_geometric_lattice
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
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
  intro C
  apply Principal.LinearGroup.lattice_order_two
  apply Fiber.product_order T reg b μ e prod
  refine albert_etale_tower M d ξ pos dim neg other central spectral art surfaces ?_ mp
  intro w odd A
  obtain ⟨centre,transfer⟩ := planes w odd A
  exact ⟨centre,transfer.arithmetic⟩

end
end ACSP.Arithmetic
