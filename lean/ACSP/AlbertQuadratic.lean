import ACSP.AlbertStrong
import ACSP.OneInversionPerfect

/-! # Rational perfectness for the Albert group from congruence for quadratic characters -/
namespace ACSP.Arithmetic
open Module Topology Hermitian NumberField IsDedekindDomain Cayley Cayley.Double
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing LocalAlbert
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group Composition.Subplane.ring
open Detection Kernel Hermitian.QuaternionModel AmbientPlane.LocalActions
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {F V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V) (d : Fˣ)
    (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : V, x ≠ 0 → 0 < ν (M.norm x))

local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "S" => albert_scalar M
local notation "Γ" => automorphisms (weights d) S
local notation "T" => Composition.Tensor.completed M
local notation "b" => Module.finBasis F (space (weights d) S)
local notation "reg" => Composition.trace_regular (Fiber.anisotropic ξ pos)
local notation "ρ" => Fiber.diagonal T reg b
local notation "H" => LocalGroups.H (Fiber.groups T reg b)


set_option maxHeartbeats 2500000 in
omit [IsTotallyReal F] in
theorem albert_dense_commutator (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d)) :
    Dense (commutator H : Set H) := by
  obtain ⟨w,⟨P⟩⟩ := Fiber.rational_pair T d dim (Fiber.anisotropic ξ pos) (Fiber.tensor_dense M)
  have hd := P.definite (Fiber.positive_norm pos)
  have norm := (QuadraticForms.reduced_norm F).model hd ξ
  have sup := Fiber.supported_reflection T reg b P dim norm neg
  exact dense_commutator_of_local (L := Fiber.groups T reg b)
    (fun z => (localNormal z).perfect (sup z).1)

set_option maxHeartbeats 2400000 in
omit [IsTotallyReal F] in
theorem albert_quadratic_perfect (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (cong : QuadraticCongruence ρ) : Group.IsPerfect Γ := by
  exact perfect_of_quadratic (albert_strong M d ξ pos dim neg localNormal)
    (albert_dense_commutator M d ξ pos dim neg localNormal) cong 3
    (Corner.rational_eighth M ξ pos dim (QuadraticForms.reduced_norm F) neg other)

end
end ACSP.Arithmetic
