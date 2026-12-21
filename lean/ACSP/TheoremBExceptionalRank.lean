import ACSP.AlbertFiniteRankTwo
import ACSP.TheoremBArithmetic

/-! # The exceptional case with rank at least two at a single place

The exceptional centrality theorem for an anisotropic form requires
this stronger local rank hypothesis. The odd-place argument on planes
does not require the comparisons at places over two. -/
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
namespace TheoremB
set_option maxHeartbeats 7500000


def rankTwoCentrality : Prop :=
  ∀ z : Pl, Corner.Local.twoParameters (Fiber.weight d z) (T z).N.scalar → CentralAway ρ z

def allPlacesF4 : Prop :=
  Nonempty (metaplecticKernel (MonoidHom.prod ρ (RealFiber.diagonal M d reg)) ≃+ RootDual F)

omit [IsTotallyReal F] in
theorem rankTwoCentrality.central (h : rankTwoCentrality ξ) : centralityF4 ξ := by
  intro z _ _
  exact h z (Corner.finite_rank_two z (T z).N ((T z).dim.symm.trans (Octonion.dimension F))
    ((T z).e.nondegenerate (T z).dim reg) (Fiber.weight d z) (T z).N.scalar)

theorem allPlacesF4.order (h : allPlacesF4 ξ) : metaplecticF4 ξ := by
  obtain ⟨e⟩ := h
  exact (Nat.card_congr e.toEquiv).trans (real_root_dual F)

theorem exceptional_rank_two (planes : arithmeticC F) (surface : surfaces F)
    (odd : oddAlgebraic F) (central : rankTwoCentrality ξ) (mp : allPlacesF4 ξ)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : exceptionalModel ξ R) : conclusion R :=
  exceptional_types ξ planes.central surface odd.types (rankTwoCentrality.central ξ central)
    (allPlacesF4.order ξ mp) R model

end TheoremB
end
end ACSP.Arithmetic
