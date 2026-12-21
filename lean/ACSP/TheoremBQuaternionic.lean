import ACSP.TheoremBInputs

/-! # The two quaternionic conclusions with uniform external inputs

Choose the negative coefficient by approximation and the complex coordinates
by the signature calculation. At odd ramification no input at 2 is needed. -/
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

variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F] (h : Common F)
    [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup W] [Module Dᵐᵒᵖ W] {σ : F →+* ℝ}
    (H : RightForm D W) (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (dim : finrank F D = 4) (real : RealDivision F D)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (reg : AffineGroup.identifies R (definingAction H.left))
local notation "Q" => ScalarFixed.coordinates fix dim
local instance : Fact (∀ r : F, r ^ 2 ≠ (Q).a + 0*r) := (Q).field_condition

def conclusion (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R] : Prop :=
  let C := AffineGroup.congruenceKernel R
  Nonempty (Kernel.Ab C ≃ₜ+ ZMod 2) ∧ Finite (Kernel.Ab C)

include h sig size fix dim real reg in
theorem odd_ramification
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D)) : conclusion R := by
  obtain ⟨c,sign⟩ := singleNegative_exists σ
  have hd := fix.definite dim real
  obtain ⟨spectral,art,surfaces⟩ := h.surface
  obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs
    (a := (Q).a) (c := c) (fun ν => (hd ν).1) sign.1
  obtain ⟨tower,van⟩ := surfaces σ c sign _ ball
  exact odd_affine_model H sig size fix dim real c R reg v odd division sign
    (h.central _ _ _ _) (h.central _ _ _ _) (h.metaplectic _ _ _) spectral ball art tower van
    (h.odd _ hd _ _)

include h sig size fix dim real reg in
theorem quaternionic (two : comparisonAtTwo F) (nh : ¬ Hamilton F D) : conclusion R := by
  obtain ⟨c,sign⟩ := singleNegative_exists σ
  have hd := fix.definite dim real
  obtain ⟨spectral,art,surfaces⟩ := h.surface
  obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs
    (a := (Q).a) (c := c) (fun ν => (hd ν).1) sign.1
  obtain ⟨tower,van⟩ := surfaces σ c sign _ ball
  refine quaternionic_affine_model H sig size fix dim real c R reg nh sign
    (h.central _ _ _ _) (h.central _ _ _ _) (fun _ => h.central _ _ _ _)
    (h.metaplectic _ _ _) spectral ball art tower van ?_ ?_
  · rintro ⟨r⟩
    exact ⟨r,h.odd _ hd r _⟩
  intro split v over _
  exact two _ hd split _ _ v over

end TheoremB
end
end ACSP.Arithmetic
