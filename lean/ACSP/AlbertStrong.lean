import ACSP.AlbertSupported
import ACSP.AlbertB
import ACSP.AlbertRationalPerfect

/-! # Strong approximation for the Albert group from the local normal subgroup theorem

The chosen plane need only be indefinite at one real embedding.
No assumption about the normal subgroups of the rational group enters here.
-/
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
theorem albert_strong (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d)) :
    DenseRange ρ := by
  obtain ⟨w,⟨P⟩⟩ := Fiber.rational_pair T d dim (Fiber.anisotropic ξ pos) (Fiber.tensor_dense M)
  have hd := P.definite (Fiber.positive_norm pos)
  have norm := (QuadraticForms.reduced_norm F).model hd ξ
  have sup := Fiber.supported_reflection T reg b P dim norm neg
  apply dense_of_supported (L := Fiber.groups T reg b) ρ localNormal
  · intro z
    exact (T z).e.local_density S (T z).starLaw (Fiber.weight_val d z) (T z).dim reg dim
      (Fiber.anisotropic ξ pos) (Fiber.tensor_dense M z) (localNormal z) (sup z).1
  intro z
  exact ⟨_,sup z⟩

end
end ACSP.Arithmetic
