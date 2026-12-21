import ACSP.TheoremBQuaternionicTypes
import ACSP.AlbertTranslations

/-! # The exceptional case using only the tame implication at an odd place -/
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

theorem exceptional_types (planes : centralityC F) (surface : surfaces F) (odd : oddTypes F)
    (central : centralityF4 ξ) (mp : metaplecticF4 ξ)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : exceptionalModel ξ R) : conclusion R := by
  obtain ⟨spectral,art,surf⟩ := surface
  obtain ⟨I,ft,dec,c,u,hu⟩ := AffineGroup.matrixModel.identifies model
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

end TheoremB
end
end ACSP.Arithmetic
