import ACSP.QuaternionicFilteredAction

/-! # Theorem B using filtered modules at the places above two -/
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
theorem quaternionic_filtered (two : AboveTwoInputs F) (nh : ¬ Hamilton F D) : conclusion R := by
  obtain ⟨c,sign⟩ := singleNegative_exists σ
  have hd := fix.definite dim real
  let law := PositiveNorms.model (reduced_norm F) hd σ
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
  by_cases split : (Q).splitAway
  · exact quaternionic_filtered_action h sign hd (fix.nonHamilton dim nh)
      (central _ _ _ _) (central _ _ _ _) (central _ _ _ _)
      spectral ball art tower van split two (mp _ _ _) Y hY
  obtain ⟨r⟩ := RamifiedPrime.exists_iff.mpr split
  exact odd_translations h sign hd r (central _ _ _ _) (central _ _ _ _)
    (mp _ _ _) spectral ball art tower van ((odd _ hd r law).translations hd) Y hY

open scoped Cayley.Octonion

theorem filtered (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : spectralInputs F)
    (odd : oddPlaceInputs F) (two : AboveTwoInputs F) (central : rankTwoCentrality σ)
    (mp : allPlacesF4 σ) : conclusion R := by
  have geo := surface.geometric.picard.surfaces
  have hilb : hilbertInputs F := fun B hd r l => (odd B hd r l).hilbert
  rcases form with ⟨D,div,star,alg,W,add,modD,H,fix,dim,real,nh,sig,size,model⟩ | ex
  · exact quaternionic_filtered planes.central mpC.order geo (oddAlgebraic.types (hilbertInputs.algebraic hilb))
      H sig size fix dim real R model two nh
  exact exceptional_rank_two σ planes geo (hilbertInputs.algebraic hilb) central mp R ex

end TheoremB
end
end ACSP.Arithmetic
