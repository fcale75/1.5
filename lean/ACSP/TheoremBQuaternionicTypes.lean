import ACSP.ComplexParity
import ACSP.TheoremBOddTypes

/-! # The quaternionic part of Theorem B with comparison on complex constituents -/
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

/-- The same odd-place comparison applies to the quaternionic planes in F₄. -/
def oddTypes (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D), B.definite →
    ∀ (r : RamifiedPrime B) (law : B.NormTheorem), InertialTransfer r law

/-- Only at places where the invariants disagree with Hamilton's algebra. -/
def twoTypes (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D), B.definite → B.splitAway →
    ∀ (law : B.NormTheorem) (v : Balls.Place F), (2 : 𝓞 F) ∈ v.asIdeal →
      ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        complexParity (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) v

variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F] (central : centralityC F) (mp : metaplecticC F)
    (surface : surfaces F) (odd : oddTypes F)
    [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup W] [Module Dᵐᵒᵖ W] {σ : F →+* ℝ}
    (H : RightForm D W) (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (dim : finrank F D = 4) (real : RealDivision F D)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (reg : AffineGroup.matrixModel R (definingAction H.left))
local notation "Q" => ScalarFixed.coordinates fix dim
local instance : Fact (∀ r : F, r ^ 2 ≠ (Q).a + 0*r) := (Q).field_condition

include central mp surface odd sig size fix dim real reg in
theorem quaternionic_types (two : twoTypes F) (nh : ¬ Hamilton F D) : conclusion R := by
  obtain ⟨c,sign⟩ := singleNegative_exists σ
  have hd := fix.definite dim real
  let law := PositiveNorms.model (reduced_norm F) hd σ
  obtain ⟨spectral,art,surf⟩ := surface
  obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs
    (a := (Q).a) (c := c) (fun ν => (hd ν).1) sign.1
  obtain ⟨tower,van⟩ := surf σ c sign _ ball
  by_cases split : (Q).splitAway
  · refine quaternionic_affine_model H sig size fix dim real c R reg.identifies nh sign
      (central _ _ _ _) (central _ _ _ _) (fun _ => central _ _ _ _)
      (mp _ _ _) spectral ball art tower van ?_ ?_
    · intro ram
      exact (RamifiedPrime.exists_iff.mp ram split).elim
    intro _ v over wrong
    have bad : ¬ ((Q).divisionAt v ↔ Odd (localDegree v)) := fun eq =>
      wrong (((fix.exists_model dim).some.divisionAt_iff_tensor v).symm.trans eq)
    exact (two _ hd split law v over bad).geometric _ hd law over _
  obtain ⟨r⟩ := RamifiedPrime.exists_iff.mpr split
  have : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap F Dᵐᵒᵖ).injective).mp inferInstance
  obtain ⟨b,h⟩ := H.coordinates sig size fix dim real
  refine AffineGroup.isometry_order R H.left reg.identifies ?_
  intro I _ _ l
  refine (lattice_order_two H.left l ?_).1
  intro Δ S _ _ _ j A Y hY
  exact odd_translations h sign hd r (central _ _ _ _) (central _ _ _ _)
    (mp _ _ _) spectral ball art tower van ((odd _ hd r law).translations hd) Y hY

end TheoremB
end
end ACSP.Arithmetic
