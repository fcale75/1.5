import ACSP.TheoremBFaithful
import ACSP.OddEpsilonInputs

/-! # Theorem B from local epsilon ratios at odd division places -/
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

open scoped Cayley.Octonion
set_option maxHeartbeats 7500000
local notation "law" => PositiveNorms.model (reduced_norm F) (fix.definite dim real) σ

include sig size in
theorem odd_epsilon
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : AffineGroup.matrixModel R (definingAction H.left))
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D))
    (central : arithmeticC F) (mp : allPlacesC F) (surface : spectralInputs F)
    (transfer : OddEpsilonInputs (fix.ramified dim v odd division) law) :
    conclusion R :=
  odd_arithmetic H sig size fix dim real R model v odd division central mp surface.geometric.picard.surfaces transfer.transfer

def oddEpsilon (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D), B.definite →
    ∀ (r : RamifiedPrime B) (norm : B.NormTheorem), OddEpsilonInputs r norm

omit [IsTotallyReal F] in
theorem oddEpsilon.algebraic (h : oddEpsilon F) : oddAlgebraic F :=
  fun B hd r l => (h B hd r l).transfer

theorem quaternionic_epsilon (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel σ R) (planes : arithmeticC F) (mp : allPlacesC F)
    (surface : spectralInputs F) (odd : oddEpsilon F) (two : ParityInputs F) :
    conclusion R := by
  obtain ⟨D,div,star,alg,W,add,modD,H,fix,dim,real,nh,sig,size,model⟩ := form
  by_cases away : ∀ v : Balls.Place F, (2 : 𝓞 F) ∉ v.asIdeal →
      ¬ NoZeroDivisors (v.adicCompletion F ⊗[F] D)
  · exact split_away H sig size fix dim real R model nh away planes mp surface two
  push Not at away
  obtain ⟨v,o,dv⟩ := away
  exact odd_epsilon H sig size fix dim real R model v o dv planes mp surface
    (odd _ (fix.definite dim real) _ _)

variable (ξ : F →+* ℝ)

theorem exceptional_epsilon (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : classifiedAlbert ξ R) (planes : arithmeticC F) (surface : spectralInputs F)
    (odd : oddEpsilon F) (central : arithmeticAlbert ξ) (mp : jordanRestriction ξ) :
    conclusion R := by
  exact exceptional_rank_two ξ planes surface.geometric.picard.surfaces
    odd.algebraic (arithmeticAlbert.rank ξ central)
    (jordanRestriction.all ξ mp) R (classifiedAlbert.model ξ form)

theorem both_types_epsilon (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel ξ R ∨ classifiedAlbert ξ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : spectralInputs F)
    (odd : oddEpsilon F) (two : ParityInputs F)
    (central : arithmeticAlbert ξ) (mp : jordanRestriction ξ) : conclusion R := by
  rcases form with q | ex
  · exact quaternionic_epsilon R q planes mpC surface odd two
  exact exceptional_epsilon ξ R ex planes surface odd central mp

theorem faithful_epsilon (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : faithfulQuaternionic ξ R ∨ faithfulAlbert ξ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : spectralInputs F)
    (odd : oddEpsilon F) (two : ParityInputs F)
    (central : arithmeticAlbert ξ) (mp : jordanRestriction ξ) : conclusion R := by
  have tr : oddTypes F := oddAlgebraic.types odd.algebraic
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


