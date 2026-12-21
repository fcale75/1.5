import ACSP.AlbertOnePlace
import ACSP.FixedSeparation

/-! # Theorem B for the Albert group from the finite relation test
on the unitary surface of each auxiliary quaternion algebra -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Kernel Cayley.Double
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fˣ} {σ : F →+* ℝ}

local notation "N" => FiniteIsometries.groups B (rowWeights d)
local notation "S" => FiniteIsometries.factors B (rowWeights d)
local notation "s" => FiniteIsometries.standard B (rowWeights d)
local notation "δ" => FiniteIsometries.diagonal B (rowWeights d)
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable [IsTotallyReal F] (d)

structure AlbertSeparated (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  higher : ∀ v, CentralAway δ v
  surface : Picard.FixedSeparation B.a d
  attachments : PlaneCoordinates.OddCuspidal r.model
    (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
    ((S).actions s) ((S).plane_standard s)

variable {d}

theorem AlbertSeparated.cuspidal {r : RamifiedPrime B} {norm : B.NormTheorem}
    (h : AlbertSeparated d r norm) (hd : B.definite)
    (neg : σ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν d.val) :
    AlbertCuspidal d σ r norm :=
  ⟨h.higher,Or.inl ((h.surface.fixed neg other).unitary (fun ν => (hd ν).1)),h.attachments⟩

end
end ACSP.Arithmetic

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
local notation "Γ" => automorphisms (weights d) S
local notation "T" => Composition.Tensor.completed M
local notation "b" => Module.finBasis F (space (weights d) S)
local notation "reg" => Composition.trace_regular (Fiber.anisotropic ξ pos)
local notation "ρ" => Fiber.diagonal T reg b
local notation "H" => LocalGroups.H (Fiber.groups T reg b)



open scoped Quaternion
attribute [local instance] Composition.Subplane.ring
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation

set_option maxHeartbeats 3100000 in
theorem albert_separated
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (localNormal : ∀ v : Pl, CentralOrFull ((T v).points d))
    {z : Pl} {r : z.adicCompletion F}
    (square : r^2 = -algebraMap F (z.adicCompletion F) d.val)
    (central : CentralAway ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertSeparated d r ((QuadraticForms.reduced_norm F).model hd ξ))
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  exact albert_at_plane M d ξ pos dim neg other localNormal square central
    size (fun hd w => (forms hd w).cuspidal hd neg other) Λ cp

end
end ACSP.Arithmetic
