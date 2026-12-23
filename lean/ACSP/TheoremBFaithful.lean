import ACSP.FaithfulMatrixAction
import ACSP.TheoremBClassified

/-! # Theorem B from a faithful generic action

The defining representation need only separate points over all rational
algebras. In type F₄ a single Albert algebra of the required real forms
suffices. No choices for other presentations of that algebra are needed. -/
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

open scoped Cayley.Octonion
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

def faithfulQuaternionic (σ : F →+* ℝ) (R : Type) [CommRing R] [HopfAlgebra ℤ R] : Prop :=
  ∃ (D : Type) (_ : DivisionRing D) (_ : StarRing D) (_ : Algebra F D)
    (W : Type) (_ : AddCommGroup W) (_ : Module Dᵐᵒᵖ W) (H : RightForm D W),
    ScalarFixed F D ∧ finrank F D = 4 ∧ RealDivision F D ∧ ¬ Hamilton F D ∧
    H.signature σ ∧ 3 ≤ finrank Dᵐᵒᵖ W ∧ AffineGroup.faithfulModel R (definingAction H.left)

def faithfulAlbert (σ : F →+* ℝ) (R : Type) [CommRing R] [HopfAlgebra ℤ R] : Prop :=
  AffineGroup.faithfulModel R (LinearGroup.action (exceptionalGroup σ))

variable {D W : Type} (central : centralityC F) (mp : metaplecticC F)
    (surface : surfaces F) (odd : oddTypes F)
    [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup W] [Module Dᵐᵒᵖ W] {σ : F →+* ℝ}
    (H : RightForm D W) (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (dim : finrank F D = 4) (real : RealDivision F D)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (reg : AffineGroup.faithfulModel R (definingAction H.left))
local notation "Q" => ScalarFixed.coordinates fix dim
local instance : Fact (∀ r : F, r ^ 2 ≠ (Q).a + 0*r) := (Q).field_condition

include central mp surface odd sig size fix dim real reg in
theorem faithful_quaternionic (two : AboveTwoInputs F) (nh : ¬ Hamilton F D) : conclusion R := by
  obtain ⟨c,sign⟩ := singleNegative_exists σ
  have hd := fix.definite dim real
  let law := PositiveNorms.model (reduced_norm F) hd σ
  obtain ⟨spectral,art,surf⟩ := surface
  obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs
    (a := (Q).a) (c := c) (fun ν => (hd ν).1) sign.1
  obtain ⟨tower,van⟩ := surf σ c sign _ ball
  have : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap F Dᵐᵒᵖ).injective).mp inferInstance
  obtain ⟨b,h⟩ := H.coordinates sig size fix dim real
  refine AffineGroup.isometry_order R H.left (reg.identifies (fun _ _ _ => rfl)) ?_
  intro I _ _ l
  refine (lattice_order_two H.left l ?_).1
  intro Δ S _ _ _ j A Y hY
  by_cases split : (Q).splitAway
  · exact quaternionic_filtered_action h sign hd (fix.nonHamilton dim nh)
      (central _ _ _ _) (central _ _ _ _) (central _ _ _ _)
      spectral ball art tower van split two (mp _ _ _) Y hY
  obtain ⟨r⟩ := RamifiedPrime.exists_iff.mpr split
  exact odd_translations h sign hd r (central _ _ _ _) (central _ _ _ _)
    (mp _ _ _) spectral ball art tower van ((odd _ hd r law).translations hd) Y hY

end TheoremB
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

theorem faithful_exceptional (planes : centralityC F) (surface : surfaces F) (odd : oddTypes F)
    (central : centralityF4 ξ) (mp : metaplecticF4 ξ)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : faithfulAlbert ξ R) : conclusion R := by
  obtain ⟨spectral,art,surf⟩ := surface
  obtain ⟨I,ft,dec,c,u,hu⟩ := model.identifies (fun _ _ _ => rfl)
  have sign := albertWeight_sign ξ
  refine AffineGroup.order_two R (LinearGroup.basisModel (exceptionalGroup ξ) c) u hu ?_
  suffices h : let C := (Principal.projection (Principal.LinearGroup.latticeRepresentation
        (exceptionalGroup ξ) c)).ker
      Nonempty (Kernel.Ab C ≃ₜ+ ZMod 2) ∧ Finite (Kernel.Ab C) from h.1
  intro C
  apply Principal.LinearGroup.lattice_order_two
  apply Fiber.product_order T reg b (exceptionalProduct ξ) (LinearEquiv.refl F _) (fun _ _ => rfl)
  refine albert_translations M d ξ pos (Octonion.dimension F) sign.1 sign.2
    central spectral art ?_ ?_ mp
  · intro a _ neg
    obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs (a := a) (c := d) neg sign.1
    exact ⟨ball,surf ξ d sign a ball⟩
  intro w ne A
  have hd := A.definite (Fiber.positive_norm pos)
  exact ⟨planes _ _ _ _,(odd _ hd (A.odd_at ne) ((QuadraticForms.reduced_norm F).model hd ξ)).translations hd⟩

theorem faithful_both (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : faithfulQuaternionic ξ R ∨ faithfulAlbert ξ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : spectralInputs F)
    (odd : oddPlaceInputs F) (two : ParityInputs F)
    (central : arithmeticAlbert ξ) (mp : jordanRestriction ξ) : conclusion R := by
  have hilb : hilbertInputs F := fun B hd r l => (odd B hd r l).hilbert
  have tr : oddTypes F := oddAlgebraic.types (hilbertInputs.algebraic hilb)
  have geo := surface.geometric.picard.surfaces
  rcases form with ⟨D,div,star,alg,W,add,modD,H,fix,dim,real,nh,sig,size,model⟩ | ex
  · exact faithful_quaternionic planes.central mpC.order geo tr H sig size fix dim real
      R model two.above nh
  exact faithful_exceptional ξ planes.central geo tr
    (rankTwoCentrality.central ξ (arithmeticAlbert.rank ξ central))
    (allPlacesF4.order ξ (jordanRestriction.all ξ mp)) R ex

end TheoremB
end
end ACSP.Arithmetic

