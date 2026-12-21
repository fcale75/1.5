import ACSP.AffineMetaplectic
import ACSP.OddLocalFactors

/-! # Theorem B using centrality and the metaplectic calculation on scalar extensions -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical
local notation "C₀" => MonoidHom.ker (Principal.projection
  (IntegralRows.representation B (Fin 3 ⊕ Fin m) (sig.diagonal m)))

variable [IsTotallyReal F]

set_option maxHeartbeats 4200000 in
include dim in
theorem odd_affine
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (surface : Picard.SurfaceComparison B.a σ (Units.mk0 a sig.nonzero))
    (forms : r.LocalFactors (PositiveNorms.model norms hd σ))
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  exact odd_local_factors sig dim hd r (from_affine B _ ambient) (from_affine B _ plane)
    surface forms (from_affine_meta B _ mp)

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_affine
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (surface : Picard.SurfaceComparison B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B, r.LocalFactors (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityGenericComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  refine quaternionic_one_level sig dim hd nonHamilton (from_affine B _ ambient)
    (from_affine B _ plane) (fun h => from_affine B _ (binary h)) surface.fixed
    ?_ other (from_affine_meta B _ mp)
  intro h
  obtain ⟨r,input⟩ := ramified h
  exact ⟨r,input.level⟩

end
end ACSP.Arithmetic

namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Kernel Cayley.Double
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fˣ} {σ : F →+* ℝ}

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable [IsTotallyReal F] (d σ)

open FiniteIsometries Detection
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
  FiniteIdeles.proper

structure AlbertAffinePlane (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  central : Affine.centrality (rowWeights d) B.a B.b σ
  surface : Picard.SurfaceComparison B.a σ d
  forms : r.LocalFactors norm

variable {d σ} {r : RamifiedPrime B} {norm : B.NormTheorem}

theorem AlbertAffinePlane.level (h : AlbertAffinePlane d σ r norm) :
    AlbertLevelPlane d σ r norm :=
  ⟨from_affine B _ h.central,h.surface.fixed,h.forms.level⟩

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
open scoped Quaternion
attribute [local instance] Composition.Subplane.ring
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation

set_option maxHeartbeats 950000 in
theorem albert_affine_planes
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (AlbertRankCentrality M d ξ pos z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertAffinePlane d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      AlbertAllConclusion M d ξ pos) := by
  obtain ⟨w,z,ne,odd,sq,h⟩ := albert_one_level M d ξ pos dim neg other
  refine ⟨w,z,ne,odd,sq,fun central forms => h central ?_⟩
  exact fun A => (forms A).level

end
end ACSP.Arithmetic
