import ACSP.TheoremBAffineModel

/-! # External theorems used uniformly over a totally real field

The statements here are hypotheses. They are independent of the integral
model, the Hermitian form, the quaternion algebra and the chosen real place.
In particular the same odd-place comparison will apply to the planes in
the proof for the exceptional group. -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

open Module LocalGroups FiniteIsometries RealIsometries QuadraticForms IntegralRows Principal
open scoped TensorProduct Classical
namespace TheoremB
set_option maxHeartbeats 6500000

variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]

/-- Centrality after adjoining one isotropic finite place. The two split
lines and the geometric type are hypotheses inside Affine.centrality. -/
def centralityC : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ) (a b : F) (σ : F →+* ℝ),
    Affine.centrality d a b σ

/-- Order of the kernel for restriction from all adeles to rational points. -/
def metaplecticC : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ) (a b : F),
    Affine.restrictionOrder d a b

/-- Restriction of the spectral centre, comparison with singular cohomology,
and generic vanishing on the algebraic tower of each Picard surface. -/
def surfaces : Prop :=
  ∃ (spectral : Picard.PELRestriction F)
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ),
    ∀ (σ : F →+* ℝ) (c : Fˣ), singleNegative σ c →
    ∀ (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (ball : Picard.BallCoordinates a σ c),
      ∃ tower : ball.AlgebraicTower,
        Picard.PELGeometricVanishing a σ c spectral.spectrum (tower.groups art)

/-- Attachment for a totally definite quaternion algebra, with preservation
of normalized level at an odd division place. -/
def oddComparison : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D), B.definite →
    ∀ (r : RamifiedPrime B) (law : B.NormTheorem), GeometricTransfer r law

/-- Additional local comparisons used only when every odd place splits. -/
def comparisonAtTwo : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D), B.definite → B.splitAway →
    ∀ (law : B.NormTheorem) (d : Fin 3 → Fˣ)
      (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
      GeometricParity d (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) v two

structure Common : Prop where
  central : centralityC F
  metaplectic : metaplecticC F
  surface : surfaces F
  odd : oddComparison F

end TheoremB
end
end ACSP.Arithmetic
