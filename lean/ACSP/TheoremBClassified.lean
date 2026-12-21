import ACSP.AlbertGroupInputs
import ACSP.TheoremBQuaternionicCases

/-! # Theorem B for the two types, with the classification input made explicit -/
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



theorem exceptional_case (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : classifiedAlbert ξ R) (planes : arithmeticC F) (surface : spectralInputs F)
    (odd : oddPlaceInputs F) (central : arithmeticAlbert ξ) (mp : jordanRestriction ξ) :
    conclusion R := by
  have hilb : hilbertInputs F := fun B hd r l => (odd B hd r l).hilbert
  exact exceptional_rank_two ξ planes surface.geometric.picard.surfaces
    (hilbertInputs.algebraic hilb) (arithmeticAlbert.rank ξ central)
    (jordanRestriction.all ξ mp) R (classifiedAlbert.model ξ form)

theorem both_types (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel ξ R ∨ classifiedAlbert ξ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : spectralInputs F)
    (odd : oddPlaceInputs F) (two : ParityInputs F)
    (central : arithmeticAlbert ξ) (mp : jordanRestriction ξ) : conclusion R := by
  rcases form with q | ex
  · exact quaternionic_cases R q planes mpC surface odd two
  exact exceptional_case ξ R ex planes surface odd central mp

end TheoremB
end
end ACSP.Arithmetic
