import ACSP.TheoremBQuaternionic
import ACSP.TheoremBExceptionalModel

/-! # The exceptional case from the same comparison on all quaternionic planes -/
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

def centralityF4 : Prop := ∀ z : Pl, AlbertRankCentrality M d ξ pos z

def metaplecticF4 : Prop :=
  Nat.card (metaplecticKernel (MonoidHom.prod ρ (RealFiber.diagonal M d reg))) = 2

theorem exceptional (h : Common F) (central : centralityF4 ξ) (mp : metaplecticF4 ξ)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (regG : AffineGroup.identifies R (LinearGroup.action (exceptionalGroup ξ))) :
    conclusion R := by
  obtain ⟨spectral,art,surfaces⟩ := h.surface
  refine exceptional_affine_model ξ R regG central spectral art ?_ ?_ mp
  · intro a _ neg
    have sign := albertWeight_sign ξ
    obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs (a := a) (c := d) neg sign.1
    exact ⟨ball,surfaces ξ d sign a ball⟩
  intro w odd A
  exact ⟨h.central _ _ _ _,h.odd _ (A.definite (Fiber.positive_norm pos)) (A.odd_at odd) _⟩

end TheoremB
end
end ACSP.Arithmetic
