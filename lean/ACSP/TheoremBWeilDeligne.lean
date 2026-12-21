import ACSP.TheoremBAlgebraic
import ACSP.ParityWD

/-! # Theorem B with geometric Frobenius and finite central characters throughout -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

open Module LocalGroups FiniteIsometries RealIsometries QuadraticForms IntegralRows Principal
open scoped TensorProduct Classical Cayley.Octonion
namespace TheoremB
set_option maxHeartbeats 6500000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {σ : F →+* ℝ} (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]

def twoWD (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D), B.definite → B.splitAway →
    ∀ (law : B.NormTheorem) (v : Balls.Place F), (2 : 𝓞 F) ∈ v.asIdeal →
      ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        parityWD (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) v

omit [IsTotallyReal F] in
theorem twoWD.types (h : twoWD F) : twoTypes F := by
  intro D _ _ _ B hd sp norm v two mismatch
  exact parityWD.complex _ hd norm (h B hd sp norm v two mismatch)

theorem weil_deligne (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (planes : centralityC F) (mpC : metaplecticC F) (surface : surfaces F)
    (odd : oddAlgebraic F) (two : twoWD F) (central : centralityF4 σ)
    (mp : metaplecticF4 σ) : conclusion R := by
  exact algebraic_types R form planes mpC surface odd two.types central mp

end TheoremB
end
end ACSP.Arithmetic
