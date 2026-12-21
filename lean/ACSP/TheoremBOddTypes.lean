import ACSP.InertialTransfer
import ACSP.TheoremBGenericFibre
import ACSP.TameTypeLevel

/-! # Theorem B at one odd ramified place from the tame implication alone

Use the type of a local factor of an actual definite automorphic
constituent. No assertion about the numerical value of a break or a
conductor is required. -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]


open Module

open LocalGroups FiniteIsometries RealIsometries QuadraticForms IntegralRows
open scoped TensorProduct Classical
variable [IsTotallyReal F]
    {W : Type} [AddCommGroup W] [Module Dᵐᵒᵖ W] {σ : F →+* ℝ}
    (H : RightForm D W) (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (dim : finrank F D = 4) (real : RealDivision F D)


open Principal
namespace TheoremB
local notation "Q" => ScalarFixed.coordinates fix dim
local notation "law" => PositiveNorms.model (reduced_norm F) (fix.definite dim real) σ
local instance : Fact (∀ r : F, r ^ 2 ≠ (Q).a + 0*r) := (Q).field_condition
set_option maxHeartbeats 7200000

include sig size in
theorem odd_inertial_types
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : AffineGroup.matrixModel R (definingAction H.left))
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D))
    (central : centralityC F) (mp : metaplecticC F) (surface : surfaces F)
    (transfer : InertialTransfer (fix.ramified dim v odd division) law) :
    conclusion R := by
  have : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap F Dᵐᵒᵖ).injective).mp inferInstance
  obtain ⟨a,sign⟩ := singleNegative_exists σ
  have hd := fix.definite dim real
  obtain ⟨spectral,art,surf⟩ := surface
  obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs
    (a := (Q).a) (c := a) (fun ν => (hd ν).1) sign.1
  obtain ⟨tower,van⟩ := surf σ a sign _ ball
  obtain ⟨b,h⟩ := H.coordinates sig size fix dim real
  refine AffineGroup.isometry_order R H.left model.identifies ?_
  intro I _ _ c
  refine (lattice_order_two H.left c ?_).1
  intro Δ S _ _ _ j A Y hY
  exact odd_translations h sign hd (fix.ramified dim v odd division)
    (central _ _ _ _) (central _ _ _ _) (mp _ _ _) spectral ball art tower van
    (transfer.translations hd) Y hY

end TheoremB
end
end ACSP.Arithmetic
