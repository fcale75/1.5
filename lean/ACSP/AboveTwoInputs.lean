import ACSP.FilteredParityModels
import ACSP.TheoremBOddPlace

/-! # Inputs for the parity argument separated by source

At each place over two use one crystalline weight predicate and one
filtered module relation for all forms and all definite algebras. -/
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

def TransferAtTwo {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {B : QuaternionModel F D} {Z : LocalNorms (F := F) L}
    (J : LocalAlgebras B Z) (v : Balls.Place F)
    (C : CrystallineInterval (Galois (v.adicCompletion F)))
    (S : SemistableModule (v.adicCompletion F)) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F) (a : Conductors F)
      (jl : ParityDivisionJL L v), ParityJL J v forms jl ∧ NormToSpecial Z v jl ∧
      PrincipalParameter ll ∧ PrincipalInertia ll ∧ SteinbergParameter ll ∧
      NewvectorLevels forms a ∧ ∀ ι : PadicAlgCl 2 ≃+* ℂ,
      HilbertWithConductors forms ll a ι ∧ IwahoriCompatibility forms ll ι v C S

def AboveTwoInputs (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (v : Balls.Place F), (2 : 𝓞 F) ∈ v.asIdeal →
  ∃ (C : CrystallineInterval (Galois (v.adicCompletion F)))
    (S : SemistableModule (v.adicCompletion F)),
    C.duality ∧ Liu (integralGalois v) C ∧ S.fullyFaithful ∧
    ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D] (B : QuaternionModel F D),
    B.definite → B.splitAway → ∀ norm : B.NormTheorem,
    let J := FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)
    TransferAtTwo J v C S

omit [IsTotallyReal F] in
theorem AboveTwoInputs.models (h : AboveTwoInputs F) (B : QuaternionModel F D)
    (hd : B.definite) (sp : B.splitAway) (norm : B.NormTheorem) (d : Fin 3 → Fˣ)
    (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal) :
    ParityOneModelComparison d
      (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) v two := by
  obtain ⟨C,S,dual,liu,ff,j⟩ := h v two
  obtain ⟨forms,ll,a,jl,tr,nor,sph,ram,spec,nv,gal⟩ := j B hd sp norm
  obtain ⟨ι⟩ := ClassSet.padic_complex 2
  exact filtered_models d two hd norm
    (tr.filtered sph ram nv (gal ι).1 nor spec dual liu ff (gal ι).2)

end TheoremB
end
end ACSP.Arithmetic
