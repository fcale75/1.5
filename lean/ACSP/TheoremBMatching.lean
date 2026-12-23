import ACSP.InfiniteSplitTransfers
import ACSP.TheoremBLocalEpsilon

/-! # Theorem B with split conductor supplied by epsilon matching alone -/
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


open TwoLines TwoLines.LatticeAtTwo FiniteIdeles

def WeightTwoMatching {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {B : QuaternionModel F D} {Z : LocalNorms (F := F) L}
    (J : LocalAlgebras B Z) (v : Balls.Place F)
    (C : CrystallineInterval (Galois (v.adicCompletion F)))
    (S : SemistableModule (v.adicCompletion F)) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F)
      (jl : ParityDivisionJL L v), ParityJL J v forms jl ∧ NormToSpecial Z v jl ∧
      PrincipalParameter ll ∧ PrincipalInertia ll ∧ SteinbergParameter ll ∧
      MatchesExponent forms ll ∧ ∀ ι : PadicAlgCl 2 ≃+* ℂ,
      WeightTwoCompatibility forms ll ι v C S

def MatchingParity (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (v : Balls.Place F), (2 : 𝓞 F) ∈ v.asIdeal →
  ∃ (C : CrystallineInterval (Galois (v.adicCompletion F)))
    (S : SemistableModule (v.adicCompletion F)),
    C.duality ∧ Liu (integralGalois v) C ∧ S.fullyFaithful ∧
    ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D] (B : QuaternionModel F D),
    B.definite → B.splitAway → ∀ norm : B.NormTheorem,
    let J := FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)
    WeightTwoMatching J v C S

omit [IsTotallyReal F] in
theorem MatchingParity.epsilon (h : MatchingParity F) : EpsilonParity F := by
  intro v two
  obtain ⟨C,S,dual,liu,ff,p⟩ := h v two
  refine ⟨C,S,dual,liu,ff,?_⟩
  intro D _ _ _ B hd sp norm
  obtain ⟨forms,ll,jl,tr,nor,sph,ram,spec,cmp,gal⟩ := p B hd sp norm
  exact ⟨InfiniteOddFactors forms,ll,jl,tr.infinite sp,nor,sph,ram,spec,cmp.restrict,
    fun ι π mem => gal ι π mem.1⟩

variable (ξ : F →+* ℝ)

theorem both_types_matching (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel ξ R ∨ classifiedAlbert ξ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : spectralInputs F)
    (odd : oddEpsilon F) (two : MatchingParity F)
    (central : arithmeticAlbert ξ) (mp : jordanRestriction ξ) : conclusion R :=
  both_types_local_epsilon ξ R form planes mpC surface odd two.epsilon central mp

theorem faithful_matching (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : faithfulQuaternionic ξ R ∨ faithfulAlbert ξ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : spectralInputs F)
    (odd : oddEpsilon F) (two : MatchingParity F)
    (central : arithmeticAlbert ξ) (mp : jordanRestriction ξ) : conclusion R :=
  faithful_local_epsilon ξ R form planes mpC surface odd two.epsilon central mp

end TheoremB
end
end ACSP.Arithmetic

