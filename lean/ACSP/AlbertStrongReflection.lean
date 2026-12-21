import ACSP.SupportedGenerators
import ACSP.AlbertWeakGenerator
import ACSP.AlbertReflectionGeneration
import ACSP.AlbertSupported
import ACSP.AlbertB
import ACSP.AlbertRationalPerfect

import ACSP.IsometryFiniteImages

/-! # No finite quotient at a finite place -/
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
theorem local_no_finite_images :
    NoFiniteImages (groups T nd b) := by
  have : CharZero P.algebra :=
    (RingHom.charZero_iff (algebraMap F P.algebra).injective).mp inferInstance
  have no := FiniteIsometries.no_finite_images P.toPair.model (rowWeights d) norm
  intro z A _ _ g x
  let f := (T z).e
  let dc := weight_val d z
  let m := P.models f dim ((T z).dim.symm.trans dim) nd
  let B := (P.toPair.extend f).model
  let W := m.localModel
  let a := reflection (weight d z) (T z).starLaw
  have axisEq : W.subgroup B (weight d z) (T z).starLaw (axis (weight d z)) = a :=
    W.unique_axis B (reflection_axis _ _)
  let e := identify T nd b z
  let v := ((L).factor z).identify e.toMulEquiv
  let E := coordinates T nd b
  obtain ⟨η,_,_,fac⟩ := P.inclusion f dc m (T z).dim nd LocalAlbert.induced v
    (e.continuous.comp ((L).projection z)) ρ rfl E.adelic (E.supported z e.toMulEquiv) norm neg
  have hit := fac (axis (weight d z))
  rw [axisEq] at hit
  have kill : g a = 1 := by
    have eq : g (v.proj _) = g (v.proj _) := congrArg (fun y => g (v.proj y)) hit
    rw [v.left] at eq
    rw [← eq]
    exact no z (((g.comp v.proj).comp η).comp ((P.finiteGroups d).factor z).incl) _
  have gen (A : Subgroup ((T z).points d)) (na : A.Normal) (h : a ∈ A) : A = ⊤ :=
    Corner.local_reflection_generates z (T z).N ((T z).dim.symm.trans dim)
      (f.nondegenerate (T z).dim nd) A h
  have kn : g.ker.Normal := inferInstance
  have full := gen g.ker kn (MonoidHom.mem_ker.mpr kill)
  exact MonoidHom.mem_ker.mp (show x ∈ g.ker by rw [full]; trivial)

end Fiber
end
end ACSP.Cayley.Double


/-! # Strong approximation for the Albert group by normal generation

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
theorem albert_strong_by_reflections (dim : finrank F V = 8)
    (neg : ξ d.val < 0) :
    DenseRange ρ := by
  obtain ⟨w,⟨P⟩⟩ := Fiber.rational_pair T d dim (Fiber.anisotropic ξ pos) (Fiber.tensor_dense M)
  have hd := P.definite (Fiber.positive_norm pos)
  have norm := (QuadraticForms.reduced_norm F).model hd ξ
  have sup := Fiber.supported_reflection T reg b P dim norm neg
  have gen (z : Pl) (A : Subgroup ((T z).points d)) (na : A.Normal)
      (h : reflection (Fiber.weight d z) (T z).starLaw ∈ A) : A = ⊤ :=
    Corner.local_reflection_generates z (T z).N ((T z).dim.symm.trans dim)
      ((T z).e.nondegenerate (T z).dim reg) A h
  apply dense_of_generators (L := Fiber.groups T reg b) ρ
  · intro z
    exact (T z).e.density_of_generator S (T z).starLaw (Fiber.weight_val d z) (T z).dim reg dim
      (Fiber.anisotropic ξ pos) (Fiber.tensor_dense M z) (gen z)
  intro z
  exact ⟨_,gen z,(sup z).2⟩

end
end ACSP.Arithmetic

