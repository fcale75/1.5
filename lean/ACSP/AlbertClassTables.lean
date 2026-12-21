import ACSP.RamifiedClassTables

/-! # The class set criterion on the quaternionic planes in the Albert model -/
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

variable [IsTotallyReal F] (d σ)


open FiniteIsometries Detection
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
  FiniteIdeles.proper

variable {centres : Picard.PELSpectrum F}
variable {d σ} {r : RamifiedPrime B} {norm : B.NormTheorem}
local notation "Z₁" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 4200000 in
theorem RamifiedPrime.ClassTables.plane (h : RamifiedPrime.ClassTables r norm)
    (central : Affine.centrality (rowWeights d) B.a B.b σ)
    (surface : Picard.PELInfiniteSurface B.a σ d centres) (hd : B.definite)
    (neg : σ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν d.val) :
    OddPlaneInput d σ r norm := by
  have pos : 0 < σ ((rowWeights d) 1).val := by
    change 0 < σ 1
    simp
  have higher := central_at_finite_place B (rowWeights d) σ norm
    (i := 0) (j := 1) neg pos ((from_affine B _ central).rank hd)
  have sep := surface.analytic.separation neg other
  refine ⟨higher,Or.inl ((sep.fixed neg other).unitary (fun ν => (hd ν).1)),⟨QuadraticForms.quadraticReciprocity F⟩,?_⟩
  have moving : PlaneCoordinates.OddMoving r.model Z₁ ((S).actions s) ((S).plane_standard s) :=
    PlaneCoordinates.trace_cuspidal hd norm h.projective
  exact moving.forms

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
theorem albert_class_tables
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
      RamifiedPrime.ClassTables (A.odd_at odd)
        ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ))
    (mp : Nat.card (metaplecticKernel (MonoidHom.prod ρ (RealFiber.diagonal M d reg))) = 2) :
    Principal.ModelOrderTwo (Fiber.integralModel T reg b) := by
  obtain ⟨w,z,_,odd,_,applyAt⟩ := albert_plane_places M d ξ pos dim neg other
  have result := applyAt (central z) (fun A => by
    have hd := A.definite (Fiber.positive_norm pos)
    let _ := A.toPair.model.field_condition
    obtain ⟨centralA,forms⟩ := planes w odd A
    obtain ⟨ball,tower,van⟩ := surfaces A.toPair.model.a (fun ν => (hd ν).1)
    exact forms.plane centralA (ball.surface (tower.compared art van)).infinite hd neg other)
  apply (Principal.model_order_two_iff (Fiber.integralModel T reg b)).mpr
  exact (result.2.2 ((FiniteIsometries.Affine.dual_iff_two (F := F) _).mpr mp)).1

end
end ACSP.Arithmetic

