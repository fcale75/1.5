import ACSP.WildPseudoTrace
import ACSP.TheoremBEtaleTower

/-! # Theorem B at an odd division place from finite trace tests -/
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


open LocalGroups

def FiniteWildTests (r : RamifiedPrime B) (law : B.NormTheorem) : Prop :=
  let J := FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)
  ∃ (φ : WildParameter r.v r.completion.Carrier) (ι : PadicAlgCl 2 ≃+* ℂ),
    SphericalTests J ι r.v ∧ WildTraceTests (r := r.divisionPlace) J φ ι ∧
      PreservesNormalizedLevel r.v φ

theorem WildTransfer.iff_finite_tests (r : RamifiedPrime B)
    (hd : B.definite) (law : B.NormTheorem) : WildTransfer r law ↔ FiniteWildTests r law := by
  rw [WildTransfer.iff_precision]
  constructor
  · rintro ⟨φ,ι,good,wild,depth⟩
    exact ⟨φ,ι,good,WildTraceComparison.tests (r := r.divisionPlace) _ φ ι wild,depth⟩
  rintro ⟨φ,ι,good,wild,depth⟩
  exact ⟨φ,ι,good,WildTraceTests.comparison (r := r.divisionPlace) _ φ ι hd law good wild,depth⟩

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

local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)
variable [IsTotallyReal F]

set_option maxHeartbeats 4500000 in
include dim in
theorem odd_finite_trace_tests
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ (Units.mk0 a sig.nonzero))
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ)
    (tower : ball.AlgebraicTower)
    (van : Picard.PELGeometricVanishing B.a σ (Units.mk0 a sig.nonzero)
      spectral.spectrum (tower.groups art))
    (φ : WildParameter r.v r.completion.Carrier)
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (good : SphericalTests (Z₁) ι r.v)
    (localTraces : WildTraceTests (r := r.divisionPlace) (Z₁) φ ι)
    (depth : PreservesNormalizedLevel r.v φ) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  exact odd_geometric_depth sig dim hd r ambient plane mp spectral.spectrum
    (ball.surface (tower.compared art van))
    ((WildTransfer.iff_finite_tests r hd _).mpr ⟨φ,ι,good,localTraces,depth⟩)

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_finite_trace_tests
    (nonHamilton : ¬ Hamilton F D)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (binary : B.splitAway → Affine.centrality (firstTwo (sig.diagonal m ∘ Sum.inl)) B.a B.b σ)
    (spectral : Picard.PELRestriction F)
    (ball : Picard.BallCoordinates B.a σ (Units.mk0 a sig.nonzero))
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ)
    (tower : ball.AlgebraicTower)
    (van : Picard.PELGeometricVanishing B.a σ (Units.mk0 a sig.nonzero)
      spectral.spectrum (tower.groups art))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B, FiniteWildTests r (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParitySchemeTraces (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  refine quaternionic_etale_tower sig dim hd nonHamilton ambient plane binary spectral ball
    art tower van ?_ other mp
  intro existsRamified
  obtain ⟨r,h⟩ := ramified existsRamified
  exact ⟨r,(WildTransfer.iff_finite_tests r hd _).mpr h⟩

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
local notation "T" => Composition.Tensor.completed M
local notation "b" => Module.finBasis F (space (weights d) S)
local notation "reg" => Composition.trace_regular (Fiber.anisotropic ξ pos)
local notation "ρ" => Fiber.diagonal T reg b

open scoped Quaternion
attribute [local instance] Composition.Subplane.ring
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation

open scoped Classical

set_option maxHeartbeats 2800000 in
theorem albert_finite_trace_tests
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
      FiniteWildTests (A.odd_at odd)
        ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ))
    (mp : Nat.card (metaplecticKernel (MonoidHom.prod ρ (RealFiber.diagonal M d reg))) = 2) :
    Principal.ModelOrderTwo (Fiber.integralModel T reg b) := by
  refine albert_etale_tower M d ξ pos dim neg other central spectral art surfaces ?_ mp
  intro w odd A
  obtain ⟨cen,trace⟩ := planes w odd A
  exact ⟨cen,(WildTransfer.iff_finite_tests (A.odd_at odd)
    (A.definite (Fiber.positive_norm pos)) _).mpr trace⟩

end
end ACSP.Arithmetic
