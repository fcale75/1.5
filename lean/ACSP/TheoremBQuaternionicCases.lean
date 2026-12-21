import ACSP.ParityInputs

/-! # The two quaternionic cases of Theorem B with separate inputs

The theorem split_away has no hypothesis on depth at odd places.
The theorem odd_place has no hypothesis on p-adic Hodge theory. -/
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

variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup W] [Module Dᵐᵒᵖ W] {σ : F →+* ℝ}
    (H : RightForm D W) (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (dim : finrank F D = 4) (real : RealDivision F D)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (reg : AffineGroup.matrixModel R (definingAction H.left))
local notation "Q" => ScalarFixed.coordinates fix dim
local instance : Fact (∀ r : F, r ^ 2 ≠ (Q).a + 0*r) := (Q).field_condition

include sig size fix dim real reg in
theorem split_away (nh : ¬ Hamilton F D)
    (away : ∀ v : Balls.Place F, (2 : 𝓞 F) ∉ v.asIdeal →
      ¬ NoZeroDivisors (v.adicCompletion F ⊗[F] D))
    (group : arithmeticC F) (kernel : allPlacesC F)
    (picard : spectralInputs F) (two : ParityInputs F) : conclusion R := by
  have central : centralityC F := group.central
  have mp : metaplecticC F := kernel.order
  have surface : surfaces F := picard.geometric.picard.surfaces
  have split : (Q).splitAway := fun v odd div =>
    away v odd (((fix.exists_model dim).some.divisionAt_iff_tensor v).mp div)
  obtain ⟨c,sign⟩ := singleNegative_exists σ
  have hd := fix.definite dim real
  obtain ⟨spectral,art,surf⟩ := surface
  obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs
    (a := (Q).a) (c := c) (fun ν => (hd ν).1) sign.1
  obtain ⟨tower,van⟩ := surf σ c sign _ ball
  have : CharZero Dᵐᵒᵖ := (RingHom.charZero_iff (algebraMap F Dᵐᵒᵖ).injective).mp inferInstance
  obtain ⟨b,h⟩ := H.coordinates sig size fix dim real
  refine AffineGroup.isometry_order R H.left reg.identifies ?_
  intro I _ _ l
  refine (lattice_order_two H.left l ?_).1
  intro Δ S _ _ _ j A Y hY
  exact quaternionic_filtered_action h sign hd (fix.nonHamilton dim nh)
    (central _ _ _ _) (central _ _ _ _) (central _ _ _ _)
    spectral ball art tower van split two.above (mp _ _ _) Y hY

theorem quaternionic_cases (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel σ R) (planes : arithmeticC F) (mp : allPlacesC F)
    (surface : spectralInputs F) (odd : oddPlaceInputs F) (two : ParityInputs F) :
    conclusion R := by
  obtain ⟨D,div,star,alg,W,add,modD,H,fix,dim,real,nh,sig,size,model⟩ := form
  by_cases away : ∀ v : Balls.Place F, (2 : 𝓞 F) ∉ v.asIdeal →
      ¬ NoZeroDivisors (v.adicCompletion F ⊗[F] D)
  · exact split_away H sig size fix dim real R model nh away planes mp surface two
  push Not at away
  obtain ⟨v,o,dv⟩ := away
  exact odd_place H sig size fix dim real R model v o dv planes mp surface
    (odd _ (fix.definite dim real) _ _)

end TheoremB
end
end ACSP.Arithmetic
