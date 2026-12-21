import ACSP.AlbertSignedForm
import ACSP.AlbertRationalCentrality
import ACSP.AlbertJordanRestriction

/-! # Three separate group inputs for the exceptional case

The classification concerns the generic fibre. Centrality concerns
finite-index subgroups after one finite place has been inverted.
The restriction formula concerns the diagonal of the Jordan group. -/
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



def classifiedAlbert (R : Type) [CommRing R] [HopfAlgebra ℤ R] : Prop :=
  ∀ a : Fˣ, signedForms (Octonion.composition F) a ξ →
    AffineGroup.matrixModel R (LinearGroup.action
      (productGroup F (fun x y : space (weights a) (albert_scalar (Octonion.composition F)) =>
        jordan x y)))

def arithmeticAlbert : Prop :=
  ∀ a : Fˣ, signedForms (Octonion.composition F) a ξ →
    ∀ z : Pl, Corner.Local.twoParameters (Fiber.weight a z) (T z).N.scalar →
      Fiber.rationalCentrality (Module.finBasis F (space (weights a) S)) z

def jordanRestriction : Prop :=
  ∀ a : Fˣ, signedForms (Octonion.composition F) a ξ →
    JordanPlaces.restrictionFormula T reg (Module.finBasis F (space (weights a) S))

omit [IsTotallyReal F] in
theorem real_forms : signedForms M d ξ :=
  signedForms_of_positive M d ξ (Octonion.dimension F) pos (albertWeight_sign ξ)

omit [IsTotallyReal F] in
theorem classifiedAlbert.model {R : Type} [CommRing R] [HopfAlgebra ℤ R]
    (h : classifiedAlbert ξ R) : exceptionalModel ξ R :=
  h d (real_forms ξ)

omit [IsTotallyReal F] in
theorem arithmeticAlbert.rank (h : arithmeticAlbert ξ) : rankTwoCentrality ξ :=
  fun z torus => Fiber.away_of_rational T reg b z (h d (real_forms ξ) z torus)

omit [IsTotallyReal F] in
theorem jordanRestriction.all (h : jordanRestriction ξ) : allPlacesF4 ξ :=
  (JordanPlaces.restriction_iff T reg b).mp (h d (real_forms ξ))

end TheoremB
end
end ACSP.Arithmetic
