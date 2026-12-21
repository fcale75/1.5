import ACSP.BinaryReciprocity
import ACSP.HamiltonFromBinary
import ACSP.FiniteQuaternionNorm

/-! # The reduced norm theorem from finite-order reciprocity -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section
open NumberField
variable {F : Type} [Field F] [NumberField F]

theorem norms_from_reciprocity
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.arithmeticPrimes F)) :
    PositiveNorms F :=
  norms_from_binary cft (FiniteIdeles.binary_reciprocity cft)

theorem hamilton_norm_from_reciprocity
    {D : Type} [DivisionRing D] [StarRing D] [Algebra F D] {B : QuaternionModel F D}
    (ha : B.a = -1) (hb : B.b = -1) (σ : F →+* ℝ)
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.arithmeticPrimes F)) :
    B.NormTheorem :=
  (norms_from_reciprocity cft).model (B := B)
    (fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num) σ

end
end ACSP.LocalQuaternion

