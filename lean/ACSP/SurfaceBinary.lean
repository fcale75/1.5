import ACSP.AlbertFrobenius
import ACSP.QuaternaryEverywhere
import ACSP.HamiltonEverywhere
import ACSP.SurfaceFrobenius
import ACSP.OddRamifiedB

/-! # Theorem B from finite-order reciprocity

The reduced norm theorem and recognition of the Hamilton algebra now
follow from the local tests at every place. Reciprocity is still used
in the treatment of automorphic forms.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.arithmeticPrimes F))
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 2100000 in
theorem odd_binary
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (r : RamifiedPrime B)
    (forms : PlaneCoordinates.OddAttachments r.model Z₁ ((S).actions s) ((S).plane_standard s)
      (FiniteIdeles.arithmeticPrimes F) cft)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact odd_frobenius sig hd dim norms nonHamilton r cft higher higherPlane forms surfaces size U cp

set_option maxHeartbeats 2100000 in
theorem surface_binary
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddAttachments r.model Z₁ ((S).actions s) ((S).plane_standard s) (FiniteIdeles.arithmeticPrimes F) cft)
    (split : B.splitAway →
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.ParityParameters (sig.diagonal m ∘ Sum.inl) Z₁ (FiniteIdeles.arithmeticPrimes F) cft)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact surface_frobenius sig dim norms hd nonHamilton cft higher higherPlane surfaces odd
    (fun away => ⟨LocalQuaternion.invariants_everywhere B,split away⟩) size U cp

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


set_option maxHeartbeats 2500000 in
theorem albert_binary
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (localNormal : ∀ z : Pl, CentralOrFull ((T z).points d))
    (higher : ∀ z : Pl, CentralAway ρ z)
    (size : Nat.card (MeasurableMeta ρ) = 2)
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.arithmeticPrimes F))
    (forms : ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
      {B : QuaternionModel F D} (hd : B.definite) (r : RamifiedPrime B),
      AlbertPlaneForms d ξ r ((QuadraticForms.reduced_norm F).model hd ξ) (FiniteIdeles.arithmeticPrimes F) cft)
    (Λ : OpenSubgroup H) (cp : IsCompact (Λ : Set H)) :
    Nonempty (Ab (congruence ρ Λ cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ Λ cp).ker) := by
  exact albert_frobenius M d ξ pos dim neg other localNormal higher size
    (QuadraticForms.reduced_norm F) cft forms Λ cp

end
end ACSP.Arithmetic
