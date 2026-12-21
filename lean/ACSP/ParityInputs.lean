import ACSP.TheoremBFiltered
import ACSP.WeightTwoConductors

/-! # The parity inputs using the newvector theorem and local Langlands -/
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

def WeightTwoTransfer {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {B : QuaternionModel F D} {Z : LocalNorms (F := F) L}
    (J : LocalAlgebras B Z) (v : Balls.Place F)
    (C : CrystallineInterval (Galois (v.adicCompletion F)))
    (S : SemistableModule (v.adicCompletion F)) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F) (a : Conductors F)
      (jl : ParityDivisionJL L v), ParityJL J v forms jl ∧ NormToSpecial Z v jl ∧
      PrincipalParameter ll ∧ PrincipalInertia ll ∧ SteinbergParameter ll ∧
      NewvectorLevels forms a ∧ LocalConductors forms ll a ∧ ∀ ι : PadicAlgCl 2 ≃+* ℂ,
      WeightTwoCompatibility forms ll ι v C S

def ParityInputs (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (v : Balls.Place F), (2 : 𝓞 F) ∈ v.asIdeal →
  ∃ (C : CrystallineInterval (Galois (v.adicCompletion F)))
    (S : SemistableModule (v.adicCompletion F)),
    C.duality ∧ Liu (integralGalois v) C ∧ S.fullyFaithful ∧
    ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D] (B : QuaternionModel F D),
    B.definite → B.splitAway → ∀ norm : B.NormTheorem,
    let J := FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)
    WeightTwoTransfer J v C S

omit [IsTotallyReal F] in
theorem ParityInputs.above (h : ParityInputs F) : AboveTwoInputs F := by
  intro v two
  obtain ⟨C,S,dual,liu,ff,p⟩ := h v two
  refine ⟨C,S,dual,liu,ff,?_⟩
  intro D _ _ _ B hd sp norm
  obtain ⟨forms,ll,a,jl,tr,nor,sph,ram,spec,nv,cond,gal⟩ := p B hd sp norm
  exact ⟨forms,ll,a,jl,tr,nor,sph,ram,spec,nv,
    fun ι => ⟨(gal ι).auxiliary cond,(gal ι).iwahori⟩⟩

end TheoremB
end
end ACSP.Arithmetic
