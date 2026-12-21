import ACSP.HilbertParityTransfer
import ACSP.TheoremBSpectral

/-! # Theorem B from separate comparisons for Hilbert modular forms -/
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


def ParityHilbert {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {B : QuaternionModel F D} {Z : LocalNorms (F := F) L}
    (J : LocalAlgebras B Z) (r : Balls.Place F) : Prop :=
  ∃ (forms : Set (FiniteFactors F)) (ll : Correspondence F) (a : Conductors F)
    (jl : ParityDivisionJL L r), ParityJL J r forms jl ∧ NormToSpecial Z r jl ∧
    PrincipalParameter ll ∧ PrincipalInertia ll ∧ NewvectorLevels forms a ∧
    ∀ ι : PadicAlgCl 2 ≃+* ℂ, HilbertWithConductors forms ll a ι ∧ HilbertAtTwo forms ll ι r

def parityHilbert (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D), B.definite → B.splitAway →
    ∀ (law : B.NormTheorem) (v : Balls.Place F), (2 : 𝓞 F) ∈ v.asIdeal →
      ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityHilbert (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) v

omit [IsTotallyReal F] in
theorem parityHilbert.wd (h : parityHilbert F) : twoWD F := by
  intro D _ _ _ B hd sp norm v two mismatch
  obtain ⟨forms,ll,a,jl,tr,nor,sph,ram,nv,glob⟩ := h B hd sp norm v two mismatch
  obtain ⟨ι⟩ := ClassSet.padic_complex 2
  exact tr.parity sph ram nv (glob ι).1 nor (glob ι).2

theorem parity_hilbert (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : spectralInputs F)
    (odd : hilbertInputs F) (two : parityHilbert F) (central : rankTwoCentrality σ)
    (mp : allPlacesF4 σ) : conclusion R :=
  spectral R form planes mpC surface odd two.wd central mp

end TheoremB
end
end ACSP.Arithmetic
